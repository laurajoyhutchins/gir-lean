"""Exercise durable archive checkpoints using actual historical seed and SQLite."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import girtools  # register the in-tree engine
from lean_verification.resources import Cost
from lean_verification.telemetry import Telemetry, DATABASE, read_database

SEED = Path(__file__).resolve().parent / 'telemetry/history.json'
from lean_verification.telemetry_archive import (BOOTSTRAP, CHECKPOINT, git_blob, json_bytes,
                                       load_archive, append_archive, restore_archive)


class ArchiveTests(unittest.TestCase):
    def bootstrap(self, root):
        raw = SEED.read_bytes()
        path = root / BOOTSTRAP
        path.parent.mkdir(parents=True)
        path.write_bytes(raw)
        cp = {"schema": 1, "bootstrap": {"path": BOOTSTRAP, "git_blob": git_blob(raw),
                                        "observations": 864},
              "batches": [], "observations": 864, "imports": 1}
        (root / CHECKPOINT).write_bytes(json_bytes(cp))
        return cp

    def test_bootstrap_append_restore_idempotence_and_tamper(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive, bank, restored = root / "archive", root / "bank", root / "restored"
            initial = self.bootstrap(archive)
            cp, rows, ledger = load_archive(archive)
            self.assertEqual(cp, initial)
            self.assertEqual(len(rows), 864)
            self.assertEqual(len(ledger), 1)
            store = Telemetry.collect(None, seed=SEED)
            store.record({"A": Cost(1.5, 200)}, {"A": "a"*64}, "b"*64, "test-run")
            store.publish(bank)
            appended = append_archive(archive, bank)
            self.assertEqual(appended["observations"], 865)
            self.assertEqual(len(appended["batches"]), 1)
            self.assertEqual(append_archive(archive, bank), appended)
            result = restore_archive(archive, restored)
            self.assertEqual(result["restored_observations"], 865)
            self.assertEqual(read_database(bank / DATABASE), read_database(restored / DATABASE))
            small = restore_archive(archive, root / "small", limit=2)
            self.assertEqual(small["archive_only_observations"], 863)
            self.assertEqual(load_archive(archive)[0], appended)
            batch = archive / "batches" / (appended["batches"][0] + ".json")
            batch.write_bytes(batch.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "content mismatch"):
                load_archive(archive)

    def test_bootstrap_tamper_rejected(self):
        with TemporaryDirectory() as tmp:
            archive = Path(tmp)
            self.bootstrap(archive)
            path = archive / BOOTSTRAP
            path.write_bytes(path.read_bytes() + b" ")
            with self.assertRaisesRegex(ValueError, "bootstrap source identity"):
                load_archive(archive)


if __name__ == "__main__":
    unittest.main()
