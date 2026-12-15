"""Advisory relational projection of the compiled Lean environment."""
import hashlib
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
    if not isinstance(binding, dict) or set(binding) != fields:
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


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"))


def expression_payload(dag):
    if (not isinstance(dag, dict) or set(dag) != {"universeArity", "root", "nodes"}
            or type(dag["universeArity"]) is not int or dag["universeArity"] < 0
            or not isinstance(dag["nodes"], list) or not dag["nodes"]
            or type(dag["root"]) is not int or dag["root"] != len(dag["nodes"]) - 1):
        raise ValueError("Malformed expression DAG")
    # This is an advisory encoding, not a decoder or Lean type checker.
    return encode(dag)


def store_expression(db, key, name, role, dag):
    payload = expression_payload(dag)
    identity = hashlib.sha256(payload.encode()).hexdigest()
    db.execute("INSERT INTO expression VALUES (?,?) ON CONFLICT(id) DO NOTHING", (identity, payload))
    if db.execute("SELECT dag FROM expression WHERE id=?", (identity,)).fetchone() != (payload,):
        raise ValueError("Expression identity collision")
    db.execute("INSERT INTO declaration_expression VALUES (?,?,?,?)", (key, name, role, identity))


KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}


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
        names.add(row["name"])
    if not names or not modules:
        raise ValueError("Empty declaration catalog")
    return [dict(row, references=sorted(set(row["references"]))) for row in rows]


def ingest(path, modules, rows, *, source_key, tool_key, binding=None):
    """Append an immutable observed snapshot; source keys do not qualify .olean files."""
    modules = sorted(set(modules))
    rows = validate_catalog(modules, rows)
    names = {row["name"] for row in rows}
    validate_binding(modules, binding)
    if binding is not None and any("typeExpr" not in row for row in rows):
        raise ValueError("Bound catalog requires expression observations")
    subject = [source_key, tool_key, modules, rows]
    if binding is not None:
        subject.append(binding)
    payload = encode(subject)
    key = hashlib.sha256(payload.encode()).hexdigest()
    boundary = sorted({n for row in rows for n in row["references"]} - names)
    path = Path(path)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("PRAGMA foreign_keys=ON")
        version = db.execute("PRAGMA user_version").fetchone()[0]
        if version == 0:
            if db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
                raise ValueError("Not a declaration database")
            db.executescript("BEGIN IMMEDIATE;\n" + SCHEMA + EXPRESSION_SCHEMA + BINDING_SCHEMA + "\nPRAGMA user_version=3; COMMIT;")
        elif version == 1:
            db.executescript("BEGIN IMMEDIATE;\n" + EXPRESSION_SCHEMA + BINDING_SCHEMA + "\nPRAGMA user_version=3; COMMIT;")
        elif version == 2:
            db.executescript("BEGIN IMMEDIATE;\n" + BINDING_SCHEMA + "\nPRAGMA user_version=3; COMMIT;")
        elif version != 3:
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
        for row in rows:
            if "typeExpr" in row:
                store_expression(db, key, row["name"], "type", row["typeExpr"])
                if row["valueExpr"] is not None:
                    store_expression(db, key, row["name"], "value", row["valueExpr"])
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
