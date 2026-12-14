"""Regression checks for operational settings and their fail-closed schema."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from girtools import config


class OperationalConfigTests(unittest.TestCase):
    def test_checked_in_config_and_ci_outputs(self):
        data = config.load()
        outputs = config.ci_outputs(data)
        self.assertEqual(outputs["ci_runner"], data["ci"]["runner"])
        self.assertEqual(outputs["verification_full_timeout_minutes"],
                         data["verification"]["full_timeout_minutes"])
        self.assertEqual(len(outputs), sum(map(len, config.SCHEMA.values())) + 1)
        self.assertEqual(outputs['compatibility_key'], config.compatibility_key(data))

    def test_invalid_values_and_unknown_keys(self):
        cases = [("replay", "jobs", 0), ("replay", "jobs", True),
                 ("cache", "retention_days", 91),
                 ("replay", "history_limit", -1),
                 ("verification", "full_timeout_minutes", 0),
                 ("ci", "runner", "self-hosted"),
                 ("ci", "runner", "ubuntu-24.04\nextra=value"),
                 ("receipts", "lookup_timeout_seconds", "10"),
                 ("replay", "skip_kernel", True)]
        for section, key, value in cases:
            with self.subTest(section=section, key=key, value=value):
                data = deepcopy(config.load())
                data[section][key] = value
                with self.assertRaises(ValueError):
                    config.validate(data)

    def test_each_reviewed_operational_field_preserves_identity(self):
        data = config.load()
        key = config.compatibility_key(data)
        for section, field in config.OPERATIONAL_ONLY:
            with self.subTest(section=section, field=field):
                modified = deepcopy(data)
                low, high = config.SCHEMA[section][field]
                modified[section][field] = high if data[section][field] == low else low
                self.assertEqual(config.compatibility_key(modified), key)
        changed = deepcopy(data)
        changed["ci"]["runner"] = next(r for r in config.SCHEMA["ci"]["runner"]
                                       if r != data["ci"]["runner"])
        self.assertNotEqual(config.compatibility_key(changed), key)
        changed["replay"]["skip_kernel"] = True
        with self.assertRaises(ValueError):
            config.compatibility_key(changed)

    def test_missing_and_malformed_config(self):
        data = config.load()
        del data["cache"]["retention_days"]
        with self.assertRaises(ValueError):
            config.validate(data)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "gir.toml"
            with self.assertRaises(FileNotFoundError):
                config.load(path)
            path.write_text("[broken")
            with self.assertRaises(ValueError):
                config.load(path)

    def test_public_hosted_cpu_cap(self):
        hosted = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted"}
        with patch.object(config, "get", return_value=32):
            self.assertEqual(config.replay_jobs(hosted, 32), 4)
            self.assertEqual(config.replay_jobs(hosted, 2), 2)
            self.assertEqual(config.replay_jobs({**hosted, "GIR_REPLAY_JOBS": "32"}, 32), 4)
            self.assertEqual(config.replay_jobs({**hosted, "GIR_REPLAY_JOBS": "4"}, 2), 2)
            self.assertEqual(config.replay_jobs({"GITHUB_ACTIONS": "true"}, 32), 4)
            self.assertEqual(config.replay_jobs({**hosted, "RUNNER_ENVIRONMENT": "self-hosted"}, 32), 32)
        self.assertEqual(config.load()["replay"]["jobs"], 4)

    def test_worker_override_and_cpu_cap(self):
        with patch.object(config, "get", return_value=8):
            self.assertEqual(config.replay_jobs({}, 3), 3)
            self.assertEqual(config.replay_jobs({}, 20), 8)
            self.assertEqual(config.replay_jobs({"GIR_REPLAY_JOBS": "4"}, 1), 4)
            for invalid in ("0", "-1", "257", "no"):
                with self.assertRaises(ValueError):
                    config.replay_jobs({"GIR_REPLAY_JOBS": invalid}, 3)


if __name__ == "__main__":
    unittest.main()
