"""Advisory relational projection of the compiled Lean environment."""
import hashlib
from dataclasses import dataclass
import json
import re
from pathlib import Path
import sqlite3
from contextlib import closing

SCHEMA = """
CREATE TABLE IF NOT EXISTS snapshot (
  id TEXT PRIMARY KEY, source_key TEXT NOT NULL, tool_key TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS module (
  snapshot TEXT NOT NULL REFERENCES snapshot(id), name TEXT NOT NULL,
  PRIMARY KEY(snapshot, name)
);
CREATE TABLE IF NOT EXISTS declaration (
  snapshot TEXT NOT NULL REFERENCES snapshot(id), name TEXT NOT NULL,
  module TEXT, kind TEXT, type TEXT, private INTEGER CHECK(private IN (0,1)),
  PRIMARY KEY(snapshot, name), FOREIGN KEY(snapshot,module) REFERENCES module(snapshot,name),
  CHECK ((module IS NULL AND kind IS NULL AND type IS NULL AND private IS NULL)
    OR (module IS NOT NULL AND kind IS NOT NULL AND type IS NOT NULL AND private IS NOT NULL))
);
CREATE TABLE IF NOT EXISTS reference (
  snapshot TEXT NOT NULL, source TEXT NOT NULL, target TEXT NOT NULL,
  PRIMARY KEY(snapshot,source,target),
  FOREIGN KEY(snapshot,source) REFERENCES declaration(snapshot,name),
  FOREIGN KEY(snapshot,target) REFERENCES declaration(snapshot,name)
);
CREATE INDEX IF NOT EXISTS reference_reverse ON reference(snapshot,target,source);
CREATE INDEX IF NOT EXISTS declaration_module ON declaration(snapshot,module);
CREATE VIEW IF NOT EXISTS local_declaration AS SELECT * FROM declaration WHERE module IS NOT NULL;
CREATE VIEW IF NOT EXISTS external_boundary AS SELECT * FROM declaration WHERE module IS NULL;
"""
EXPRESSION_SCHEMA = """
CREATE TABLE expression (
  id TEXT PRIMARY KEY, dag TEXT NOT NULL UNIQUE
);
CREATE TABLE declaration_expression (
  snapshot TEXT NOT NULL, name TEXT NOT NULL, role TEXT NOT NULL CHECK(role IN ('type','value')),
  expression TEXT NOT NULL REFERENCES expression(id), PRIMARY KEY(snapshot,name,role),
  FOREIGN KEY(snapshot,name) REFERENCES declaration(snapshot,name)
);
CREATE INDEX expression_users ON declaration_expression(expression,snapshot,name);
"""


BINDING_SCHEMA = """
CREATE TABLE IF NOT EXISTS snapshot_binding (
  snapshot TEXT PRIMARY KEY REFERENCES snapshot(id), binding TEXT NOT NULL
);
"""


METADATA_SCHEMA = """
CREATE TABLE declaration_metadata (
  snapshot TEXT NOT NULL, name TEXT NOT NULL, payload TEXT NOT NULL,
  PRIMARY KEY(snapshot,name),
  FOREIGN KEY(snapshot,name) REFERENCES declaration(snapshot,name)
);
CREATE TABLE recursor_rule_expression (
  snapshot TEXT NOT NULL, name TEXT NOT NULL, rule_index INTEGER NOT NULL CHECK(rule_index>=0),
  expression TEXT NOT NULL REFERENCES expression(id),
  PRIMARY KEY(snapshot,name,rule_index),
  FOREIGN KEY(snapshot,name) REFERENCES declaration_metadata(snapshot,name)
);
CREATE INDEX recursor_rule_users ON recursor_rule_expression(expression,snapshot,name);
"""


def catalog_destination(root, path):
    root, path = Path(root).resolve(), Path(path).resolve()
    if path.is_relative_to(root) and not path.is_relative_to(root / ".lake"):
        raise ValueError("Place the advisory database outside the project or under .lake")
    return path


def validate_binding(modules, binding):
    """Validate the shape of an observation reference, not its authority."""
    if binding is None:
        return
    fields = {"method", "module_keys", "local_objects_sha256", "external_preparation",
              "external_root_keys", "axiom_obligation", "external_identity_mode",
              "compilation_key"}
    optional = {"lowered_ir", "module_object_keys", "expression_modules"}
    if (not isinstance(binding, dict) or not fields <= binding.keys()
            or not binding.keys() <= fields | optional
            or ("module_object_keys" in binding) != ("expression_modules" in binding)):
        raise ValueError("Malformed replay catalog binding")
    def key(value):
        return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None
    if (binding["method"] not in {"source-replay", "lake-compilation"}
            or binding["external_identity_mode"] not in {"module-closure", "whole-environment"}
            or not isinstance(binding["module_keys"], dict)
            or set(binding["module_keys"]) != set(modules)
            or not isinstance(binding["external_root_keys"], dict)
            or any(not isinstance(n, str) or not n or not key(k)
                   for n, k in binding["external_root_keys"].items())
            or not all(key(k) for k in binding["module_keys"].values())
            or not all(key(binding[n]) for n in
                       ("local_objects_sha256", "external_preparation", "axiom_obligation"))
            or (binding["method"] == "lake-compilation" and not key(binding["compilation_key"]))
            or (binding["method"] == "source-replay" and binding["compilation_key"] is not None)):
        raise ValueError("Malformed replay catalog binding")

    if "module_object_keys" in binding:
        keys, eligible = binding["module_object_keys"], binding["expression_modules"]
        if (not isinstance(keys, dict) or set(keys) != set(modules)
                or not all(map(key, keys.values())) or not isinstance(eligible, list)
                or any(not isinstance(m, str) or m not in keys for m in eligible)
                or eligible != sorted(set(eligible))):
            raise ValueError("Malformed expression reuse provenance")

    if "lowered_ir" in binding:
        from .lowered_ir import validate_index
        validate_index(modules, binding["lowered_ir"])

def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


@dataclass(frozen=True, slots=True)
class StoredExpression:
    """Canonical payload read from a digest-checked historical snapshot.

    Internal to catalog capture. Its content identity is checked while reading
    the historical SQLite transaction; publication requires the exact existing
    expression row, rather than accepting a new blob under this identity.
    """
    identity: str
    payload: str
    universe_arity: int


def expression_arity(dag):
    return dag.universe_arity if isinstance(dag, StoredExpression) else dag["universeArity"]


def expression_payload(dag):
    if isinstance(dag, StoredExpression):
        return dag.payload
    if (not isinstance(dag, dict) or set(dag) != {"universeArity", "root", "nodes"}
            or type(dag["universeArity"]) is not int or dag["universeArity"] < 0
            or not isinstance(dag["nodes"], list) or not dag["nodes"]
            or type(dag["root"]) is not int or dag["root"] != len(dag["nodes"]) - 1):
        raise ValueError("Malformed expression DAG")
    # This is an advisory encoding, not a decoder or Lean type checker.
    return encode(dag)


def intern_expression(db, dag, *, interned=None):
    payload = expression_payload(dag)
    stored = isinstance(dag, StoredExpression)
    identity = dag.identity if stored else hashlib.sha256(payload.encode()).hexdigest()
    if interned is not None and identity in interned:
        if interned[identity] != payload:
            raise ValueError("Expression identity collision")
        return identity
    if not stored:
        db.execute("INSERT INTO expression VALUES (?,?) ON CONFLICT(id) DO NOTHING", (identity, payload))
    # Historical observations may only link to their already-verified payload.
    # If the database was replaced or altered since capture, fail closed.
    if db.execute("SELECT dag FROM expression WHERE id=?", (identity,)).fetchone() != (payload,):
        raise ValueError("Expression identity collision or missing stored expression")
    if stored and interned is not None:
        interned[identity] = payload
    return identity


def store_expression(db, key, name, role, dag, *, interned=None):
    db.execute("INSERT INTO declaration_expression VALUES (?,?,?,?)",
               (key, name, role, intern_expression(db, dag, interned=interned)))


KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}


# Match the variant fields exported by Lean 4.36 ConstantInfo. Type and
# ordinary value expressions are already stored separately.
METADATA_FIELDS = {
    "axiom": {"isUnsafe"},
    "definition": {"safety", "hints", "all"},
    "theorem": {"all"},
    "opaque": {"isUnsafe", "all"},
    "quotient": {"quotKind"},
    "inductive": {"numParams", "numIndices", "all", "ctors", "numNested", "isRec", "isUnsafe", "isReflexive"},
    "constructor": {"induct", "cidx", "numParams", "numFields", "isUnsafe"},
    "recursor": {"all", "numParams", "numIndices", "numMotives", "numMinors", "k", "isUnsafe", "rules"},
}
COMMON_METADATA = {"name", "universeArity", "reducibility"}


def natural(value):
    return type(value) is int and value >= 0


def structural_name(value):
    while isinstance(value, list):
        if value == ["anonymous"]:
            return True
        if len(value) != 3:
            return False
        tag, parent, suffix = value
        if not (tag == "str" and isinstance(suffix, str) or tag == "num" and natural(suffix)):
            return False
        value = parent
    return False


def validate_metadata(row):
    if ("kernelMetadata" in row) != ("ruleExprs" in row):
        raise ValueError("Incomplete kernel metadata observation")
    if "kernelMetadata" not in row:
        return
    m, rules = row["kernelMetadata"], row["ruleExprs"]
    if (not isinstance(m, dict) or m.keys() != COMMON_METADATA | METADATA_FIELDS[row["kind"]]
            or not isinstance(rules, list) or "typeExpr" not in row
            or not structural_name(m["name"]) or not natural(m["universeArity"])
            or m["universeArity"] != expression_arity(row["typeExpr"])
            or m["reducibility"] not in ("[reducible]", "[semireducible]", "[irreducible]",
                                         "[implicit_reducible]", "[instance_reducible]")):
        raise ValueError("Malformed kernel metadata")
    for field in ("numParams", "numIndices", "numNested", "numFields", "cidx", "numMotives", "numMinors"):
        if field in m and not natural(m[field]):
            raise ValueError("Malformed kernel metadata count")
    for field in ("isUnsafe", "isRec", "isReflexive", "k"):
        if field in m and type(m[field]) is not bool:
            raise ValueError("Malformed kernel metadata flag")
    for field in ("all", "ctors"):
        if field in m and (not isinstance(m[field], list) or not all(map(structural_name, m[field]))):
            raise ValueError("Malformed kernel metadata name list")
    if "induct" in m and not structural_name(m["induct"]):
        raise ValueError("Malformed constructor parent")
    if "safety" in m and m["safety"] not in ("safe", "unsafe", "partial"):
        raise ValueError("Malformed definition safety")
    if "hints" in m:
        hints = m["hints"]
        if not (hints in (["opaque"], ["abbrev"]) or isinstance(hints, list)
                and len(hints) == 2 and hints[0] == "regular" and natural(hints[1]) and hints[1] < 2**32):
            raise ValueError("Malformed reducibility hints")
    if "quotKind" in m and m["quotKind"] not in ("type", "ctor", "lift", "ind"):
        raise ValueError("Malformed quotient kind")
    descriptors = m.get("rules", [])
    if not isinstance(descriptors, list) or len(descriptors) != len(rules):
        raise ValueError("Incomplete recursor reduction rules")
    for descriptor, dag in zip(descriptors, rules):
        if (not isinstance(descriptor, dict) or descriptor.keys() != {"ctor", "nfields"}
                or not structural_name(descriptor["ctor"]) or not natural(descriptor["nfields"])):
            raise ValueError("Malformed recursor rule descriptor")
        expression_payload(dag)
        if expression_arity(dag) != m["universeArity"]:
            raise ValueError("Recursor rule universe arity mismatch")


COMPILER_FLAGS = {"nospecialize", "weakSpecialize", "neverExtract", "noncomputable",
                  "markedMeta", "csimpTheorem", "ioUnitBuiltinInit", "ioUnitRegularInit"}
COMPILER_FIELDS = COMPILER_FLAGS | {"inline", "specialize", "extern", "export", "implementedBy",
                                   "csimp", "builtinInit", "regularInit", "projection"}


def compiler_references(metadata):
    """Validate selected extension observations and derive executable edges.

    These targets are not logical references and never enter the axiom graph.
    """
    if metadata is None:
        return set()
    if not isinstance(metadata, dict) or metadata.keys() != COMPILER_FIELDS:
        raise ValueError("Malformed compiler metadata")
    m = metadata
    if (any(type(m[f]) is not bool for f in COMPILER_FLAGS)
            or m["inline"] not in (None, "inline", "noinline", "macro_inline",
                                   "inline_if_reduce", "always_inline")
            or (m["specialize"] is not None and
                (not isinstance(m["specialize"], list) or not all(map(natural, m["specialize"]))))
            or (m["export"] is not None and not structural_name(m["export"]))):
        raise ValueError("Malformed compiler attribute")
    if m["extern"] is not None:
        if not isinstance(m["extern"], list):
            raise ValueError("Malformed extern entries")
        for entry in m["extern"]:
            if not isinstance(entry, list) or not (
                    entry == ["opaque"]
                    or len(entry) == 2 and entry[0] == "adhoc" and structural_name(entry[1])
                    or len(entry) == 3 and entry[0] in ("inline", "standard")
                    and structural_name(entry[1]) and isinstance(entry[2], str)):
                raise ValueError("Malformed extern entry")
    targets = set()

    def add(value):
        if (not isinstance(value, dict) or value.keys() != {"name", "display"}
                or not structural_name(value["name"]) or not isinstance(value["display"], str)
                or not value["display"]):
            raise ValueError("Malformed compiler reference")
        targets.add(value["display"])

    for field in ("implementedBy", "builtinInit", "regularInit"):
        if m[field] is not None:
            add(m[field])
    csimp = m["csimp"]
    if csimp is not None:
        if not isinstance(csimp, dict) or csimp.keys() != {"target", "theorem"}:
            raise ValueError("Malformed compiler rewrite")
        add(csimp["target"])
        add(csimp["theorem"])
    projection = m["projection"]
    if projection is not None:
        if (not isinstance(projection, dict) or projection.keys() != {"ctor", "numParams", "index", "fromClass"}
                or not natural(projection["numParams"]) or not natural(projection["index"])
                or type(projection["fromClass"]) is not bool):
            raise ValueError("Malformed projection metadata")
        add(projection["ctor"])
    return targets


def validate_catalog(modules, rows):
    """Normalize one observed catalog for all consumers, without qualifying it."""
    modules = sorted(set(modules))
    rows = sorted(rows, key=lambda row: row["name"])
    names = set()
    for row in rows:
        if (not isinstance(row["name"], str) or not row["name"] or row["name"] in names
                or row["module"] not in modules or row["kind"] not in KINDS
                or not isinstance(row["type"], str) or type(row["privateName"]) is not bool
                or not isinstance(row["references"], list)
                or any(not isinstance(n, str) or not n for n in row["references"])):
            raise ValueError("Malformed declaration catalog")
        if ("typeExpr" in row) != ("valueExpr" in row):
            raise ValueError("Incomplete expression observation")
        if "typeExpr" in row:
            expression_payload(row["typeExpr"])
            if row["valueExpr"] is not None:
                expression_payload(row["valueExpr"])
        validate_metadata(row)
        if "compilerMetadata" in row:
            if "kernelMetadata" not in row or row["compilerMetadata"] is None:
                raise ValueError("Incomplete compiler metadata observation")
            compiler_references(row["compilerMetadata"])
        names.add(row["name"])
    if not names or not modules:
        raise ValueError("Empty declaration catalog")
    return [dict(row, references=sorted(set(row["references"]))) for row in rows]


def encoded_row(row):
    """Use canonical stored DAG text directly, preserving the legacy row encoding."""
    if not (isinstance(row.get("typeExpr"), StoredExpression)
            or isinstance(row.get("valueExpr"), StoredExpression)
            or any(isinstance(dag, StoredExpression) for dag in row.get("ruleExprs", []))):
        yield encode(row)
        return
    yield "{"
    for i, (field, value) in enumerate(sorted(row.items())):
        if i:
            yield ","
        yield encode(field) + ":"
        if isinstance(value, StoredExpression):
            yield value.payload
        elif field == "ruleExprs":
            yield "["
            for j, dag in enumerate(value):
                if j:
                    yield ","
                yield dag.payload if isinstance(dag, StoredExpression) else encode(dag)
            yield "]"
        else:
            yield encode(value)
    yield "}"


def snapshot_digest(source_key, tool_key, modules, rows, binding=None):
    """Hash the existing canonical list encoding without a snapshot-sized string."""
    h = hashlib.sha256()
    h.update((encode([source_key, tool_key, modules])[:-1] + ",[").encode())
    separator = b""
    for row in rows:
        h.update(separator)
        for part in encoded_row(row):
            h.update(part.encode())
        separator = b","
    h.update(b"]")
    if binding is not None:
        h.update(b",")
        h.update(encode(binding).encode())
    h.update(b"]")
    return h.hexdigest()


def ingest(path, modules, rows, *, source_key, tool_key, binding=None):
    """Append an immutable observed snapshot; source keys do not qualify .olean files."""
    modules = sorted(set(modules))
    rows = validate_catalog(modules, rows)
    names = {row["name"] for row in rows}
    validate_binding(modules, binding)
    if binding is not None and "lowered_ir" in binding:
        from .lowered_ir import validate_links
        validate_links(rows, binding["lowered_ir"])
    if binding is not None and any("typeExpr" not in row for row in rows):
        raise ValueError("Bound catalog requires expression observations")
    key = snapshot_digest(source_key, tool_key, modules, rows, binding)
    boundary = sorted(({n for row in rows for n in row["references"]} |
                       {n for row in rows for n in compiler_references(row.get("compilerMetadata"))}) - names)
    path = Path(path)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("PRAGMA foreign_keys=ON")
        version = db.execute("PRAGMA user_version").fetchone()[0]
        if version == 0:
            if db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
                raise ValueError("Not a declaration database")
            db.executescript("BEGIN IMMEDIATE;\n" + SCHEMA + EXPRESSION_SCHEMA + BINDING_SCHEMA + METADATA_SCHEMA + "\nPRAGMA user_version=4; COMMIT;")
        elif version == 1:
            db.executescript("BEGIN IMMEDIATE;\n" + EXPRESSION_SCHEMA + BINDING_SCHEMA + METADATA_SCHEMA + "\nPRAGMA user_version=4; COMMIT;")
        elif version == 2:
            db.executescript("BEGIN IMMEDIATE;\n" + BINDING_SCHEMA + METADATA_SCHEMA + "\nPRAGMA user_version=4; COMMIT;")
        elif version == 3:
            db.executescript("BEGIN IMMEDIATE;\n" + METADATA_SCHEMA + "\nPRAGMA user_version=4; COMMIT;")
        elif version != 4:
            raise ValueError("Unsupported declaration database schema")
        db.execute("BEGIN IMMEDIATE")
        if db.execute("SELECT 1 FROM snapshot WHERE id=?", (key,)).fetchone():
            return key
        db.execute("INSERT INTO snapshot VALUES (?,?,?)", (key, source_key, tool_key))
        if binding is not None:
            db.execute("INSERT INTO snapshot_binding VALUES (?,?)", (key, encode(binding)))
        db.executemany("INSERT INTO module VALUES (?,?)", ((key, m) for m in modules))
        db.executemany("INSERT INTO declaration VALUES (?,?,?,?,?,?)", (
            (key, r["name"], r["module"], r["kind"], r["type"], int(r["privateName"])) for r in rows))
        db.executemany("INSERT INTO declaration(snapshot,name) VALUES (?,?)", ((key, n) for n in boundary))
        db.executemany("INSERT INTO reference VALUES (?,?,?)", (
            (key, r["name"], n) for r in rows for n in r["references"]))
        interned = {}
        for row in rows:
            if "typeExpr" in row:
                store_expression(db, key, row["name"], "type", row["typeExpr"], interned=interned)
                if row["valueExpr"] is not None:
                    store_expression(db, key, row["name"], "value", row["valueExpr"], interned=interned)
            if "kernelMetadata" in row:
                metadata = dict(row["kernelMetadata"])
                if "compilerMetadata" in row:
                    metadata["compiler"] = row["compilerMetadata"]
                db.execute("INSERT INTO declaration_metadata VALUES (?,?,?)",
                           (key, row["name"], encode(metadata)))
                for i, dag in enumerate(row["ruleExprs"]):
                    db.execute("INSERT INTO recursor_rule_expression VALUES (?,?,?,?)",
                               (key, row["name"], i, intern_expression(db, dag, interned=interned)))
    return key


def closure_many(db, snapshot, roots, *, reverse=False):
    """Multi-root reachability in observed edges, including absent seed names."""
    source, target = ("target", "source") if reverse else ("source", "target")
    sql = f"""WITH RECURSIVE reach(name) AS (
        SELECT value FROM json_each(?) UNION
        SELECT r.{target} FROM reference r JOIN reach a ON r.{source}=a.name
        WHERE r.snapshot=?) SELECT name FROM reach ORDER BY name"""
    return [row[0] for row in db.execute(sql, (encode(sorted(set(roots))), snapshot))]


def closure(db, snapshot, root, *, reverse=False):
    """Reachability in observed direct edges only; external stubs are not expanded."""
    if not db.execute("SELECT 1 FROM declaration WHERE snapshot=? AND name=?", (snapshot, root)).fetchone():
        raise ValueError("Unknown declaration in snapshot")
    return closure_many(db, snapshot, [root], reverse=reverse)
