"""Migration tests using real SQLite transactions and immutable parent banks."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import sqlite3
import unittest

import girtools  # register the in-tree engine
from lean_verification.resources import Cost
from lean_verification.telemetry import DATABASE, LEGACY, Telemetry, read_database

SEED = Path(__file__).resolve().parent / 'telemetry/history.json'

KEY = "a" * 64
ENV = "b" * 64


def legacy(bank, modules):
    bank.mkdir(exist_ok=True)
    (bank / LEGACY).write_text(json.dumps({"schema": 1, "modules": modules}))


class TelemetryTests(unittest.TestCase):
    def test_historical_seed(self):
        store = Telemetry.collect(None, seed=SEED)
        self.assertEqual(len(store.rows), 864)
        self.assertEqual(len({row[2] for row in store.rows.values()}), 288)
        self.assertTrue(all(row[4] is None and row[5] is None for row in store.rows.values()))
        self.assertFalse(store.rejected)
        # Exercise the complete committed backfill, not just parsing the seed.
        with TemporaryDirectory() as tmp:
            bank = Path(tmp)
            store.publish(bank)
            rows, ledger = read_database(bank / DATABASE)
            self.assertEqual(len(rows), 864)
            self.assertEqual(dict((r[0], r) for r in rows), store.rows)
            self.assertEqual(dict((r[0], r) for r in ledger), store.imports)
            again = Telemetry.collect(bank, seed=SEED)
            again.publish(bank)
            self.assertEqual(read_database(bank / DATABASE), (rows, ledger))
            print("Historical migration reconciled: 864 observations, 288 modules; repeated import unchanged")

    def test_transaction_idempotence_parent_and_missing_rss(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            parent, bank = root / "parent", root / "bank"
            first = {"A": {"seconds": 2.5, "memory_mib": 1000}}
            legacy(parent, first)
            legacy(bank, first | {"B": {"seconds": 1, "memory_mib": None}})
            parent_bytes = (parent / LEGACY).read_bytes()
            store = Telemetry.collect(bank, [parent], seed=None)
            self.assertEqual(len(store.rows), 2)
            self.assertEqual(len(store.imports), 2)
            store.record({"A": Cost(1.25, None)}, {"A": KEY}, ENV, "test-run")
            store.publish(bank)
            self.assertFalse((bank / LEGACY).exists())
            self.assertEqual((parent / LEGACY).read_bytes(), parent_bytes)
            rows, ledger = read_database(bank / DATABASE)
            self.assertEqual(len(rows), 3)
            self.assertEqual(len(ledger), 2)
            actual = next(row for row in rows if row[-1] == "replay")
            self.assertIsNone(actual[4])
            again = Telemetry.collect(bank, [parent], seed=None)
            again.publish(bank)
            self.assertEqual(read_database(bank / DATABASE), (rows, ledger))
            self.assertEqual(again.estimates({"A": KEY}, ENV)["A"], Cost(1.25, 1000))
            child = root / "child"
            migrated = Telemetry.collect(child, [bank], seed=None)
            migrated.publish(child)
            self.assertEqual(read_database(child / DATABASE), (rows, ledger))

    def test_reject_bad_source_without_destroying_it(self):
        with TemporaryDirectory() as tmp:
            bank = Path(tmp)
            legacy(bank, {"A": {"seconds": -1, "memory_mib": 5}})
            before = (bank / LEGACY).read_bytes()
            store = Telemetry.collect(bank, seed=None)
            self.assertTrue(store.rejected)
            self.assertFalse(store.rows)
            store.publish(bank)
            self.assertEqual((bank / LEGACY).read_bytes(), before)

    def test_transaction_rolls_back_on_conflicting_ledger(self):
        with TemporaryDirectory() as tmp:
            bank = Path(tmp)
            original = Telemetry.collect(None, seed=None)
            original.record({"A": Cost(2, 100)}, {"A": KEY}, ENV, "first")
            original.publish(bank)
            before = read_database(bank / DATABASE)
            candidate = Telemetry.collect(bank, seed=None)
            candidate.record({"B": Cost(3, None)}, {"B": KEY}, ENV, "second")
            digest = "c" * 64
            with sqlite3.connect(bank / DATABASE) as conn:
                conn.execute("INSERT INTO imports VALUES (?, ?, ?)", (digest, "legacy-json", 1))
            candidate.imports[digest] = (digest, "legacy-json", 2)
            with self.assertRaisesRegex(ValueError, "ledger reconciliation"):
                candidate.publish(bank)
            rows, ledger = read_database(bank / DATABASE)
            self.assertEqual(rows, before[0])
            self.assertEqual(ledger, [(digest, "legacy-json", 1)])

    def test_unknown_db_schema_does_not_overwrite(self):
        with TemporaryDirectory() as tmp:
            bank = Path(tmp)
            with sqlite3.connect(bank / DATABASE) as conn:
                conn.execute("PRAGMA user_version=999")
            legacy(bank, {"A": {"seconds": 1, "memory_mib": None}})
            store = Telemetry.collect(bank, seed=None)
            with self.assertRaises(ValueError):
                store.publish(bank)
            self.assertTrue((bank / LEGACY).exists())
            with sqlite3.connect(bank / DATABASE) as conn:
                self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], 999)


if __name__ == "__main__":
    unittest.main()
