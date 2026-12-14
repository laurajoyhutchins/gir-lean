"""Strict envelope regression tests; no kernel build required."""
import unittest
import girtools  # register the in-repository engine
from lean_verification.certificates import certificate, valid_shape, decode_json, json_bytes, SCHEMA


class CertificateTests(unittest.TestCase):
    def test_round_trip(self):
        record = certificate("module", {"key": "k", "name": "M"}, {"files": {}})
        self.assertEqual(decode_json(json_bytes(record)), record)
        self.assertTrue(valid_shape(record, "module", {"key", "name"}, {"files"}))

    def test_fail_closed(self):
        record = certificate("module", {"key": "k", "name": "M"}, {"files": {}})
        for invalid in ({**record, "schema": SCHEMA - 1}, {**record, "schema": True},
                        {**record, "kind": "qualification"}, {**record, "extra": 1},
                        {**record, "subject": {"key": "k"}}, {**record, "evidence": []}):
            self.assertFalse(valid_shape(invalid, "module", {"key", "name"}, {"files"}))
        for invalid in ('{"schema":3,"schema":3}', '{"nested":{"x":1,"x":2}}',
                        '{"x":NaN}', '{"x":Infinity}', '{"x":-Infinity}'):
            with self.assertRaises(ValueError):
                decode_json(invalid)


class ReceiptIntegrationTests(unittest.TestCase):
    def test_bank_and_embedded_records(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from lean_verification.replay_cache import EvidenceBank, encode_record, decode_record

        key = "a" * 64
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = EvidenceBank(root, history_limit=0)
            bank.publish(key, "obligation", "test", {"output.txt": b"passed"})
            entry = bank.entry(key)
            receipt_path = entry / "receipt.json"
            record = decode_json(receipt_path.read_bytes())
            self.assertEqual(record["schema"], SCHEMA)
            self.assertEqual(bank.lookup(key, "obligation", "test", {"output.txt"},
                                         {"output.txt"}, read_output=True),
                             (root, "passed"))
            # An existing file hash is not enough without the exact kind/identity.
            self.assertIsNone(bank.lookup(key, "module", "test", {"output.txt"},
                                          {"output.txt"}))
            for invalid in ({**record, "schema": 2},
                            {**record, "kind": "module"},
                            {**record, "subject": {"key": "b" * 64, "name": "test"}},
                            {"schema": 1, "key": key, "kind": "obligation",
                             "name": "test", "files": record["evidence"]["files"]}):
                receipt_path.write_bytes(json_bytes(invalid))
                self.assertIsNone(bank.lookup(key, "obligation", "test",
                                              {"output.txt"}, {"output.txt"}))
            receipt_path.write_bytes(json_bytes(record))
            (entry / "output.txt").write_bytes(b"tampered")
            self.assertIsNone(bank.lookup(key, "obligation", "test", {"output.txt"},
                                          {"output.txt"}, read_output=True))
        data = {"context": "abc", "roots": ["A"]}
        record = encode_record(key, "preparation", "external", data)
        self.assertEqual(decode_record(record, key, "preparation", "external"), data)
        self.assertIsNone(decode_record(record, key, "module", "external"))
        record["evidence"]["data"] = {"context": "abc", "roots": ["B"]}
        self.assertIsNone(decode_record(record, key, "preparation", "external"))


if __name__ == "__main__":
    unittest.main()
