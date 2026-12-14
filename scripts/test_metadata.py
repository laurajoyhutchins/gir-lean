"""Regression tests for semantic names and identity-bearing metadata."""
import unittest
from unittest.mock import patch
from girtools import metadata as m


class MetadataTests(unittest.TestCase):
    def keys(self, **overrides):
        args = dict(platform="Linux-X64", compatibility="a"*64,
                    lake_inputs="b"*64, replay_inputs="c"*64, sources="d"*64,
                    run_id=123, attempt=1)
        return m.hosted_keys(**(args | overrides))

    def test_stable_names_and_restore_prefixes(self):
        keys = self.keys()
        self.assertTrue(keys["lake_key"].startswith(keys["lake_prefix"]))
        self.assertTrue(keys["replay_key"].startswith(keys["replay_source_prefix"]))
        self.assertTrue(keys["replay_source_prefix"].startswith(keys["replay_prefix"]))
        self.assertEqual(keys["qualification_name"], "gir-qualification")
        self.assertEqual(keys["bank_name"], "gir-replay-cache-1")
        self.assertTrue(keys["replay_key"].startswith("gir-replay-"))
        self.assertNotIn("-v1-", keys["replay_key"])
        self.assertNotIn("-v2-", keys["lake_key"])

    def test_changes_propagate_only_to_dependent_keys(self):
        base = self.keys()
        source = self.keys(sources="e"*64)
        self.assertNotEqual(base["lake_key"], source["lake_key"])
        self.assertNotEqual(base["replay_key"], source["replay_key"])
        self.assertEqual(base["replay_prefix"], source["replay_prefix"])
        retry = self.keys(attempt=2)
        self.assertEqual(base["lake_key"], retry["lake_key"])
        self.assertEqual(base["replay_source_prefix"], retry["replay_source_prefix"])
        self.assertNotEqual(base["replay_key"], retry["replay_key"])
        self.assertNotEqual(base["bank_name"], retry["bank_name"])
        with patch.dict(m.CACHE_SCHEMAS, replay=m.CACHE_SCHEMAS["replay"]+1):
            changed = self.keys()
        self.assertEqual(base["lake_key"], changed["lake_key"])
        self.assertNotEqual(base["replay_prefix"], changed["replay_prefix"])
        with patch.object(m.certificates, "SCHEMA", m.certificates.SCHEMA+1):
            self.assertNotEqual(base["replay_prefix"], self.keys()["replay_prefix"])

    def test_compilation_identity_is_independent_of_verifier_inputs(self):
        base = self.keys()
        verifier = self.keys(replay_inputs="f"*64)
        self.assertEqual(base["lake_key"], verifier["lake_key"])
        self.assertEqual(base["lake_prefix"], verifier["lake_prefix"])
        self.assertNotEqual(base["replay_prefix"], verifier["replay_prefix"])
        toolchain = self.keys(lake_inputs="f"*64)
        self.assertNotEqual(base["lake_prefix"], toolchain["lake_prefix"])
        source = self.keys(sources="f"*64)
        self.assertNotEqual(base["lake_key"], source["lake_key"])
        self.assertEqual(base["lake_prefix"], source["lake_prefix"])

    def test_dependency_roots_and_invalid_metadata(self):
        first = m.dependency_keys("Linux-X64", "a"*64, "b"*64)
        other = m.dependency_keys("Linux-X64", "a"*64, "c"*64)
        self.assertEqual(first["prefix"], other["prefix"])
        self.assertNotEqual(first["key"], other["key"])
        for invalid in ({"sources": ""}, {"compatibility": "bad"},
                        {"attempt": 0}, {"run_id": 0}, {"platform": "Linux-ARM64"}):
            with self.assertRaises(ValueError):
                self.keys(**invalid)


if __name__ == "__main__":
    unittest.main()
