import sqlite3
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
            with sqlite3.connect(path) as db:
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
            with sqlite3.connect(path) as db:
                self.assertEqual(db.execute("SELECT count(*) FROM snapshot").fetchone(), (2,))

    def test_refuse_foreign_database(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "foreign.sqlite"
            with sqlite3.connect(path) as db:
                db.execute("CREATE TABLE unrelated(x)")
            with self.assertRaises(ValueError):
                ingest(path, ["M"], [row("A")], source_key="s", tool_key="t")


if __name__ == "__main__":
    unittest.main()
