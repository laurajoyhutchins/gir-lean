import sqlite3
from contextlib import closing
import tempfile
import unittest
from pathlib import Path
from lean_verification.declaration_store import ingest, closure


def row(name, refs=(), kind="definition"):
    return dict(name=name, module="M", kind=kind, type="Nat", privateName=False, references=list(refs))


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
                self.assertEqual(db.execute("PRAGMA user_version").fetchone(), (2,))
                self.assertEqual(db.execute("SELECT name FROM declaration WHERE snapshot='legacy'").fetchall(), [("A",)])
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_expression WHERE snapshot='legacy'").fetchone(), (0,))
                self.assertEqual(db.execute("SELECT count(*) FROM expression").fetchone(), (1,))
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_expression WHERE snapshot=?", (key,)).fetchone(), (2,))
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [dict(row("A"), typeExpr=dag)], source_key="s", tool_key="t")

    def test_refuse_foreign_database(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "foreign.sqlite"
            with closing(sqlite3.connect(path)) as db, db:
                db.execute("CREATE TABLE unrelated(x)")
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [row("A")], source_key="s", tool_key="t")


if __name__ == "__main__":
    unittest.main()
