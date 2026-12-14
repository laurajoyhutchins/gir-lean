"""Offline regression for release identity, platform handling and checksum pins."""
from copy import deepcopy
from dataclasses import asdict
from pathlib import Path
from tempfile import TemporaryDirectory
import tomllib
import unittest

from girtools import toolchain


class ToolchainTests(unittest.TestCase):
    def setUp(self):
        self.pin = (toolchain.ROOT / "lean-toolchain").read_text()
        self.lock = tomllib.loads((toolchain.ROOT / toolchain.LOCK_NAME).read_text())

    def test_current_release(self):
        r = toolchain.load("Linux-X64")
        self.assertEqual(r.tag, self.pin.strip().split(":")[1])
        self.assertEqual(r.archive, r.directory + ".tar.zst")
        self.assertEqual(r.url, "https://github.com/leanprover/lean4/releases/download/"
                         + r.tag + "/" + r.archive)
        self.assertEqual(r.sha256, self.lock["releases"][r.tag][r.platform]["sha256"])
        self.assertTrue(all("\n" not in value for value in asdict(r).values()))
        toolchain.check_version(r, f"Lean (version {r.tag[1:]}, x86_64, commit abc, Release)")
        for version in ("Lean (version 0.0.0, Release)", "unexpected"):
            with self.assertRaises(ValueError):
                toolchain.check_version(r, version)

    def test_future_pin_requires_explicit_checksum(self):
        tag = "v999.1.2"
        pin = "leanprover/lean4:" + tag
        lock = deepcopy(self.lock)
        with self.assertRaises(ValueError):
            toolchain.resolve(pin, lock, "Linux-X64")
        lock["releases"][tag] = {"Linux-X64": {"sha256": "a" * 64}}
        r = toolchain.resolve(pin, lock, "Linux-X64")
        self.assertEqual(r.archive, "lean-999.1.2-linux.tar.zst")
        self.assertEqual(r.sha256, "a" * 64)

    def test_fail_closed(self):
        for pin in ("nightly", "leanprover/lean4:stable", "evil:v4.36.0",
                    "leanprover/lean4:v4.36.0/../../bad", self.pin.strip() + "\nextra"):
            with self.subTest(pin=pin), self.assertRaises(ValueError):
                toolchain.resolve(pin, self.lock, "Linux-X64")
        for platform in ("Linux-ARM64", "Windows-X64", "Linux-X64\nbad"):
            with self.assertRaises(ValueError):
                toolchain.resolve(self.pin, self.lock, platform)
        tag = self.pin.strip().split(":")[1]
        for entry in ({}, {"sha256": "a" * 63}, {"sha256": "g" * 64},
                      {"sha256": "a" * 64, "url": "https://example.invalid"}):
            bad = deepcopy(self.lock)
            bad["releases"][tag]["Linux-X64"] = entry
            with self.assertRaises(ValueError):
                toolchain.resolve(self.pin, bad, "Linux-X64")

    def test_missing_lock(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(self.pin)
            with self.assertRaises(FileNotFoundError):
                toolchain.load("Linux-X64", root)


if __name__ == "__main__":
    unittest.main()
