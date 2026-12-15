"""Advisory relational projection of the compiled Lean environment."""
import hashlib
import json
from pathlib import Path
import sqlite3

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
        names.add(row["name"])
    if not names or not modules:
        raise ValueError("Empty declaration catalog")
    return [dict(row, references=sorted(set(row["references"]))) for row in rows]


def ingest(path, modules, rows, *, source_key, tool_key):
    """Append an immutable observed snapshot; source keys do not qualify .olean files."""
    modules = sorted(set(modules))
    rows = validate_catalog(modules, rows)
    names = {row["name"] for row in rows}
    payload = json.dumps([source_key, tool_key, modules, rows], sort_keys=True, separators=(",", ":"))
    key = hashlib.sha256(payload.encode()).hexdigest()
    boundary = sorted({n for row in rows for n in row["references"]} - names)
    path = Path(path)
    with sqlite3.connect(path) as db:
        db.execute("PRAGMA foreign_keys=ON")
        version = db.execute("PRAGMA user_version").fetchone()[0]
        if version == 0:
            if db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
                raise ValueError("Not a declaration database")
            db.executescript("BEGIN IMMEDIATE;\n" + SCHEMA + "\nPRAGMA user_version=1; COMMIT;")
        elif version != 1:
            raise ValueError("Unsupported declaration database schema")
        db.execute("BEGIN IMMEDIATE")
        if db.execute("SELECT 1 FROM snapshot WHERE id=?", (key,)).fetchone():
            return key
        db.execute("INSERT INTO snapshot VALUES (?,?,?)", (key, source_key, tool_key))
        db.executemany("INSERT INTO module VALUES (?,?)", ((key, m) for m in modules))
        db.executemany("INSERT INTO declaration VALUES (?,?,?,?,?,?)", (
            (key, r["name"], r["module"], r["kind"], r["type"], int(r["privateName"])) for r in rows))
        db.executemany("INSERT INTO declaration(snapshot,name) VALUES (?,?)", ((key, n) for n in boundary))
        db.executemany("INSERT INTO reference VALUES (?,?,?)", (
            (key, r["name"], n) for r in rows for n in r["references"]))
    return key


def closure(db, snapshot, root, *, reverse=False):
    """Reachability in observed direct edges only; external stubs are not expanded."""
    if not db.execute("SELECT 1 FROM declaration WHERE snapshot=? AND name=?", (snapshot, root)).fetchone():
        raise ValueError("Unknown declaration in snapshot")
    source, target = ("target", "source") if reverse else ("source", "target")
    sql = f"""WITH RECURSIVE reach(name) AS (
        SELECT ? UNION SELECT r.{target} FROM reference r JOIN reach a ON r.{source}=a.name
        WHERE r.snapshot=?) SELECT name FROM reach ORDER BY name"""
    return [row[0] for row in db.execute(sql, (root, snapshot))]
