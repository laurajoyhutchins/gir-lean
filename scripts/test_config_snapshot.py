"""Exercise actual snapshot keys on a synthetic tracked project, without Lean."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch
from girtools import config
from lean_verification import replay_cache
from girtools.input_manifest import TOOL_FILES, FROZEN, InputManifest


class SnapshotConfigTests(unittest.TestCase):
    def test_operational_change_preserves_keys_and_runner_change_invalidates(self):
        with TemporaryDirectory() as tmp, patch.dict(os.environ, {"GITHUB_ACTIONS": "false"}):
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "A.lean"
            source.write_text("def a := 1\n")
            settings = root / config.CONFIG_NAME
            original = config.CONFIG_PATH.read_text()
            settings.write_text(original)
            for name in (TOOL_FILES - {config.CONFIG_NAME}) | {FROZEN}:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text('')
            subprocess.run(["git", "-C", tmp, "add", "."], check=True)
            project = SimpleNamespace(root=root)
            modules = {"A": SimpleNamespace(path=source, source_root=root,
                                             options=(), imports=())}
            actual = subprocess.check_output
            def run(args, **kwargs):
                if args[0] == "lean":
                    return "Lean test version"
                return actual(args, **kwargs)
            with patch.object(replay_cache.subprocess, "check_output", side_effect=run):
                def keys():
                    return replay_cache.snapshot(project, modules, ["A"], manifest=InputManifest.capture(root))
                first = keys()
                changed = re.sub(r"(?m)^jobs = (\d+)$",
                                 lambda m: "jobs = " + str(1 if int(m[1]) != 1 else 2), original)
                self.assertNotEqual(original, changed)
                settings.write_text(changed)
                self.assertEqual(keys(), first)
                runner = config.load()["ci"]["runner"]
                alternate = next(r for r in config.SCHEMA["ci"]["runner"] if r != runner)
                settings.write_text(changed.replace(runner, alternate))
                self.assertNotEqual(keys(), first)
                settings.write_text(original)
                source.write_text("def a := 2\n")
                self.assertNotEqual(keys(), first)
                settings.write_text("[broken")
                with self.assertRaises(ValueError):
                    keys()
                settings.unlink()
                with self.assertRaises(ValueError):
                    keys()


if __name__ == "__main__":
    unittest.main()
