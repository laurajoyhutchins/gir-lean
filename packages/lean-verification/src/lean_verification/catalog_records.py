"""Shared immutable declaration versions; snapshot-facing SQL stays relational."""
import hashlib
import sqlite3
from .declaration_store import encode, intern_expression

VERSION = 5

RECORD_SCHEMA = """
CREATE TABLE declaration_record (
  id INTEGER PRIMARY KEY, identity TEXT NOT NULL UNIQUE,
  name TEXT NOT NULL, module TEXT NOT NULL, kind TEXT NOT NULL,
  type TEXT NOT NULL, private INTEGER NOT NULL CHECK(private IN (0,1)),
  metadata TEXT, UNIQUE(id,name,module)
);
CREATE TABLE declaration_member (
  snapshot TEXT NOT NULL REFERENCES snapshot(id), name TEXT NOT NULL,
  module TEXT, record INTEGER,
  PRIMARY KEY(snapshot,name),
  CHECK ((module IS NULL AND record IS NULL) OR (module IS NOT NULL AND record IS NOT NULL)),
  FOREIGN KEY(snapshot,module) REFERENCES module(snapshot,name),
  FOREIGN KEY(record,name,module) REFERENCES declaration_record(id,name,module)
) WITHOUT ROWID;
CREATE INDEX declaration_member_module ON declaration_member(snapshot,module);
CREATE INDEX declaration_member_record ON declaration_member(record,snapshot);
CREATE TABLE record_reference (
  record INTEGER NOT NULL REFERENCES declaration_record(id), target TEXT NOT NULL,
  PRIMARY KEY(record,target)
) WITHOUT ROWID;
CREATE INDEX record_reference_reverse ON record_reference(target,record);
CREATE TABLE record_expression (
  record INTEGER NOT NULL REFERENCES declaration_record(id),
  role TEXT NOT NULL CHECK(role IN ('type','value')),
  expression TEXT NOT NULL REFERENCES expression(id), PRIMARY KEY(record,role)
) WITHOUT ROWID;
CREATE INDEX record_expression_users ON record_expression(expression,record);
CREATE TABLE record_rule (
  record INTEGER NOT NULL REFERENCES declaration_record(id),
  rule_index INTEGER NOT NULL CHECK(rule_index>=0),
  expression TEXT NOT NULL REFERENCES expression(id), PRIMARY KEY(record,rule_index)
) WITHOUT ROWID;
CREATE INDEX record_rule_users ON record_rule(expression,record);
"""

VIEWS = """
CREATE VIEW declaration AS
  SELECT m.snapshot,m.name,m.module,r.kind,r.type,r.private FROM declaration_member m
  LEFT JOIN declaration_record r ON r.id=m.record;
CREATE VIEW local_declaration AS SELECT * FROM declaration WHERE module IS NOT NULL;
CREATE VIEW external_boundary AS SELECT * FROM declaration WHERE module IS NULL;
CREATE VIEW reference AS
  SELECT m.snapshot,m.name AS source,r.target FROM declaration_member m
  JOIN record_reference r ON r.record=m.record;
CREATE VIEW declaration_expression AS
  SELECT m.snapshot,m.name,e.role,e.expression FROM declaration_member m
  JOIN record_expression e ON e.record=m.record;
CREATE VIEW declaration_metadata AS
  SELECT m.snapshot,m.name,r.metadata AS payload FROM declaration_member m
  JOIN declaration_record r ON r.id=m.record WHERE r.metadata IS NOT NULL;
CREATE VIEW recursor_rule_expression AS
  SELECT m.snapshot,m.name,r.rule_index,r.expression FROM declaration_member m
  JOIN record_rule r ON r.record=m.record;
"""


def execute_schema(db, script):
    """Unlike executescript(), do not commit the caller's transaction."""
    pending = ""
    for line in script.splitlines(keepends=True):
        pending += line
        if sqlite3.complete_statement(pending):
            db.execute(pending)
            pending = ""
    if pending.strip():
        raise ValueError("Incomplete catalog schema statement")


def intern_record(db, fields, refs, expressions, rules):
    """Content identity includes all projected fields and links, not snapshot ID."""
    identity = hashlib.sha256(encode([fields, refs, expressions, rules]).encode()).hexdigest()
    inserted = db.execute("""INSERT INTO declaration_record(identity,name,module,kind,type,private,metadata)
        VALUES (?,?,?,?,?,?,?) ON CONFLICT(identity) DO NOTHING RETURNING id""",
                          (identity, *fields)).fetchone()
    if inserted is not None:
        record = inserted[0]
        db.executemany("INSERT INTO record_reference VALUES (?,?)", ((record, target) for target in refs))
        db.executemany("INSERT INTO record_expression VALUES (?,?,?)", ((record, *pair) for pair in expressions))
        db.executemany("INSERT INTO record_rule VALUES (?,?,?)", ((record, *pair) for pair in rules))
        return record
    existing = db.execute("""SELECT id,name,module,kind,type,private,metadata
        FROM declaration_record WHERE identity=?""", (identity,)).fetchone()
    record = existing[0]
    if (existing[1:] != fields
            or [r[0] for r in db.execute("SELECT target FROM record_reference WHERE record=? ORDER BY target", (record,))] != refs
            or db.execute("SELECT role,expression FROM record_expression WHERE record=? ORDER BY role", (record,)).fetchall() != expressions
            or db.execute("SELECT rule_index,expression FROM record_rule WHERE record=? ORDER BY rule_index", (record,)).fetchall() != rules):
        raise ValueError("Declaration record identity collision or corruption")
    return record


def publish_rows(db, key, rows, boundary):
    interned = {}
    for row in rows:
        metadata = None
        if "kernelMetadata" in row:
            fields = dict(row["kernelMetadata"])
            if "compilerMetadata" in row:
                fields["compiler"] = row["compilerMetadata"]
            metadata = encode(fields)
        fields = (row["name"], row["module"], row["kind"], row["type"], int(row["privateName"]), metadata)
        expressions = [(role, intern_expression(db, row[field], interned=interned))
                       for role, field in (("type", "typeExpr"), ("value", "valueExpr"))
                       if row.get(field) is not None]
        rules = [(i, intern_expression(db, dag, interned=interned))
                 for i, dag in enumerate(row.get("ruleExprs", []))]
        record = intern_record(db, fields, row["references"], expressions, rules)
        db.execute("INSERT INTO declaration_member VALUES (?,?,?,?)", (key, row["name"], row["module"], record))
    db.executemany("INSERT INTO declaration_member(snapshot,name) VALUES (?,?)", ((key, name) for name in boundary))
    # A shared record's edges are scoped by membership, not duplicated as FKs.
    # Require every edge target to resolve before the snapshot can be committed.
    if db.execute("""SELECT 1 FROM reference r LEFT JOIN declaration_member m
        ON m.snapshot=r.snapshot AND m.name=r.target
        WHERE r.snapshot=? AND m.name IS NULL LIMIT 1""", (key,)).fetchone():
        raise ValueError("Incomplete declaration reference membership")


def migrate_v4(db):
    """Replace legacy rows with shared records in one caller-owned transaction."""
    if db.execute("PRAGMA foreign_key_check").fetchone():
        raise ValueError("Invalid legacy catalog foreign keys")
    execute_schema(db, RECORD_SCHEMA)
    for snapshot, name, module, kind, typ, private, metadata in db.execute("""
        SELECT d.snapshot,d.name,d.module,d.kind,d.type,d.private,m.payload
        FROM declaration d LEFT JOIN declaration_metadata m
          ON m.snapshot=d.snapshot AND m.name=d.name ORDER BY d.snapshot,d.name"""):
        record = None
        if module is not None:
            subject = (snapshot, name)
            refs = [r[0] for r in db.execute("SELECT target FROM reference WHERE snapshot=? AND source=? ORDER BY target", subject)]
            expressions = db.execute("SELECT role,expression FROM declaration_expression WHERE snapshot=? AND name=? ORDER BY role", subject).fetchall()
            rules = db.execute("SELECT rule_index,expression FROM recursor_rule_expression WHERE snapshot=? AND name=? ORDER BY rule_index", subject).fetchall()
            record = intern_record(db, (name, module, kind, typ, private, metadata), refs, expressions, rules)
        db.execute("INSERT INTO declaration_member VALUES (?,?,?,?)", (snapshot, name, module, record))
    for view in ("local_declaration", "external_boundary"):
        db.execute(f"DROP VIEW {view}")
    tables = ("recursor_rule_expression", "declaration_metadata", "declaration_expression", "reference", "declaration")
    for table in tables:
        db.execute(f"ALTER TABLE {table} RENAME TO legacy_{table}")
    execute_schema(db, VIEWS)
    for table in tables:
        # Prove exact relational preservation before discarding old storage.
        for left, right in ((table, f"legacy_{table}"), (f"legacy_{table}", table)):
            if db.execute(f"SELECT * FROM {left} EXCEPT SELECT * FROM {right} LIMIT 1").fetchone():
                raise ValueError("Catalog migration changed projection: " + table)
    for table in tables:
        db.execute(f"DROP TABLE legacy_{table}")
    if db.execute("PRAGMA foreign_key_check").fetchone():
        raise ValueError("Invalid migrated catalog foreign keys")


def ensure_schema(db):
    from .declaration_store import (SNAPSHOT_SCHEMA, EXPRESSION_OBJECT_SCHEMA,
        EXPRESSION_SCHEMA, BINDING_SCHEMA, METADATA_SCHEMA)
    version = db.execute("PRAGMA user_version").fetchone()[0]
    if version == VERSION:
        return
    if version == 0:
        if db.execute("SELECT 1 FROM sqlite_master LIMIT 1").fetchone():
            raise ValueError("Not a declaration database")
        execute_schema(db, SNAPSHOT_SCHEMA + EXPRESSION_OBJECT_SCHEMA + BINDING_SCHEMA + RECORD_SCHEMA + VIEWS)
    elif version in {1, 2, 3, 4}:
        if version == 1:
            execute_schema(db, EXPRESSION_SCHEMA)
        if version <= 2:
            execute_schema(db, BINDING_SCHEMA)
        if version <= 3:
            execute_schema(db, METADATA_SCHEMA)
        migrate_v4(db)
    else:
        raise ValueError("Unsupported declaration database schema")
    db.execute(f"PRAGMA user_version={VERSION}")
