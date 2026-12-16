import sqlite3
from contextlib import closing
import tempfile
import unittest
from pathlib import Path
from lean_verification.declaration_store import (ingest, closure, validate_catalog, snapshot_digest,
    encode, intern_expression, compiler_references)


def row(name, refs=(), kind="definition"):
    return dict(name=name, module="M", kind=kind, type="Nat", privateName=False, references=list(refs))


def legacy_ingest(path, version, modules, rows, *, source_key, tool_key, binding=None):
    """Write a genuine pre-v5 fixture without a second live ingestion path."""
    from lean_verification.declaration_store import SCHEMA, EXPRESSION_SCHEMA, BINDING_SCHEMA, METADATA_SCHEMA
    rows = validate_catalog(modules, rows)
    key = snapshot_digest(source_key, tool_key, modules, rows, binding)
    with closing(sqlite3.connect(path)) as db, db:
        db.execute("PRAGMA foreign_keys=ON")
        schema = SCHEMA + (EXPRESSION_SCHEMA if version >= 2 else "")
        schema += BINDING_SCHEMA if version >= 3 else ""
        schema += METADATA_SCHEMA if version >= 4 else ""
        db.executescript(schema + f"PRAGMA user_version={version};")
        db.execute("INSERT INTO snapshot VALUES (?,?,?)", (key, source_key, tool_key))
        if binding is not None:
            db.execute("INSERT INTO snapshot_binding VALUES (?,?)", (key, encode(binding)))
        db.executemany("INSERT INTO module VALUES (?,?)", ((key, m) for m in modules))
        db.executemany("INSERT INTO declaration VALUES (?,?,?,?,?,?)", (
            (key, r["name"], r["module"], r["kind"], r["type"], int(r["privateName"])) for r in rows))
        boundary = sorted(({n for r in rows for n in r["references"]} |
                           {n for r in rows for n in compiler_references(r.get("compilerMetadata"))})
                          - {r["name"] for r in rows})
        db.executemany("INSERT INTO declaration(snapshot,name) VALUES (?,?)", ((key, n) for n in boundary))
        db.executemany("INSERT INTO reference VALUES (?,?,?)", ((key, r["name"], n) for r in rows for n in r["references"]))
        for r in rows:
            for role, field in (("type", "typeExpr"), ("value", "valueExpr")):
                if r.get(field) is not None:
                    db.execute("INSERT INTO declaration_expression VALUES (?,?,?,?)", (key, r["name"], role, intern_expression(db, r[field])))
            if "kernelMetadata" in r:
                metadata = dict(r["kernelMetadata"])
                if "compilerMetadata" in r:
                    metadata["compiler"] = r["compilerMetadata"]
                db.execute("INSERT INTO declaration_metadata VALUES (?,?,?)", (key, r["name"], encode(metadata)))
                for i, dag in enumerate(r["ruleExprs"]):
                    db.execute("INSERT INTO recursor_rule_expression VALUES (?,?,?,?)", (key, r["name"], i, intern_expression(db, dag)))
    return key


class StoreTests(unittest.TestCase):
    def test_snapshots_and_boundary(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "declarations.sqlite"
            rows = [row("A", ["B", "Nat.add", "B"]), row("B", ["A"]), row("C", ["B"])]
            key = ingest(path, ["M"], rows, source_key="s", tool_key="t")
            self.assertEqual(key, ingest(path, ["M"], reversed(rows), source_key="s", tool_key="t"))
            other = ingest(path, ["M"], [row("A")], source_key="s2", tool_key="t")
            self.assertNotEqual(key, other)
            with closing(sqlite3.connect(path)) as db, db:
                self.assertEqual(closure(db, key, "A"), ["A", "B", "Nat.add"])
                self.assertEqual(closure(db, key, "B", reverse=True), ["A", "B", "C"])
                self.assertEqual(closure(db, other, "A"), ["A"])
                self.assertEqual(db.execute("SELECT name FROM external_boundary").fetchall(), [("Nat.add",)])
                self.assertEqual(db.execute("SELECT count(*) FROM snapshot").fetchone(), (2,))
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
                with self.assertRaises(ValueError):
                    closure(db, other, "B")
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [row("A"), row("A")], source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, db:
                self.assertEqual(db.execute("SELECT count(*) FROM snapshot").fetchone(), (2,))

    def test_expression_migration_preserves_old_observations(self):
        from lean_verification.declaration_store import SCHEMA
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "legacy.sqlite"
            with closing(sqlite3.connect(path)) as db, db:
                db.executescript(SCHEMA + "PRAGMA user_version=1;")
                db.execute("INSERT INTO snapshot VALUES ('legacy','s','t')")
                db.execute("INSERT INTO module VALUES ('legacy','M')")
                db.execute("INSERT INTO declaration VALUES ('legacy','A','M','definition','Nat',0)")
            dag = dict(universeArity=0, root=0, nodes=[["nat", 1]])
            observed = dict(row("A"), typeExpr=dag, valueExpr=dag)
            key = ingest(path, ["M"], [observed], source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, db:
                self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (5,))
                self.assertEqual(db.execute("SELECT name FROM declaration WHERE snapshot='legacy'").fetchall(), [("A",)])
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_expression WHERE snapshot='legacy'").fetchone(), (0,))
                self.assertEqual(db.execute("SELECT count(*) FROM expression").fetchone(), (1,))
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_expression WHERE snapshot=?", (key,)).fetchone(), (2,))
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [dict(row("A"), typeExpr=dag)], source_key="s", tool_key="t")

    def test_shared_records_and_edges(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "shared.sqlite"
            rows = [row("A", ["B", "External"]), row("B", ["A"])]
            keys = [ingest(path, ["M"], rows, source_key=str(i), tool_key="t") for i in range(5)]
            changed = ingest(path, ["M"], [rows[0], row("B", ["External"])], source_key="edit", tool_key="t")
            with closing(sqlite3.connect(path)) as db:
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_record").fetchone(), (3,))
                self.assertEqual(db.execute("SELECT count(*) FROM record_reference").fetchone(), (4,))
                self.assertEqual(db.execute("SELECT count(*) FROM reference").fetchone(), (18,))
                self.assertEqual(db.execute("SELECT count(DISTINCT record) FROM declaration_member WHERE name='A'").fetchone(), (1,))
                self.assertEqual(closure(db, keys[0], "B"), ["A", "B", "External"])
                self.assertEqual(closure(db, changed, "B"), ["B", "External"])
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
                self.assertEqual(db.execute("SELECT type FROM sqlite_master WHERE name='reference'").fetchone(), ("view",))
            # The stored content identity cannot silently alias a changed record.
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("UPDATE declaration_record SET type='bad' WHERE name='A'")
            with self.assertRaisesRegex(ValueError, "record identity collision"):
                ingest(path, ["M"], rows, source_key="bad", tool_key="t")
            with closing(sqlite3.connect(path)) as db:
                self.assertEqual(db.execute("SELECT count(*) FROM snapshot").fetchone(), (6,))

    def test_failed_migration_rolls_back(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "legacy.sqlite"
            legacy = legacy_ingest(path, 4, ["M"], [row("A", ["External"])], source_key="s", tool_key="t")
            # A legacy FK-valid boundary stub cannot own outgoing references in
            # the shared representation. Refuse rather than discard the edge.
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("INSERT INTO reference VALUES (?,?,?)", (legacy, "External", "A"))
            with self.assertRaisesRegex(ValueError, "migration changed projection"):
                ingest(path, ["M"], [row("B")], source_key="s2", tool_key="t")
            with closing(sqlite3.connect(path)) as db:
                self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (4,))
                self.assertEqual(db.execute("SELECT count(*) FROM reference").fetchone(), (2,))
                self.assertIsNone(db.execute("SELECT name FROM sqlite_master WHERE name='declaration_record'").fetchone())
                self.assertEqual(db.execute("SELECT count(*) FROM snapshot").fetchone(), (1,))

    def test_refuse_foreign_database(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "foreign.sqlite"
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("CREATE TABLE unrelated(x)")
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [row("A")], source_key="s", tool_key="t")


if __name__ == "__main__":
    unittest.main()
