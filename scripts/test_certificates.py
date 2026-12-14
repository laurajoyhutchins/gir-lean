"""Strict envelope regression tests; no kernel build required."""
import unittest
from girtools.certificates import certificate, valid_shape, decode_json, json_bytes, SCHEMA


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


if __name__ == "__main__":
    unittest.main()
