"""Round-local baseline reuse with actual Lean artifacts and invalidation."""
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from lean_verification.baseline_pool import BaselinePool
from lean_verification.descent import compile_variant


class BaselineReuse(unittest.TestCase):
    def test_native_baseline_and_overlay_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            env = dict(os.environ, LEAN_PATH=str(root))
            modules = {n: SimpleNamespace(name=n, path=root / (n + ".lean"),
                                          options=("-DwarningAsError=true",)) for n in ("A", "B")}
            a = b"def a (n : Nat) : Nat := n + 1\n"
            b = b"import A\ndef b (n : Nat) : Nat := a n + 10\n"
            for n, source in (("A", a), ("B", b)):
                modules[n].path.write_bytes(source)
            pool = BaselinePool(root / "pool", root, str(root))
            calls = []
            def build(*args):
                calls.append(args[3].name)
                compile_variant(*args)
            def materialize(where, n, source, preceding=()):
                pool.materialize(build, root, env, root / where, modules[n], source, preceding=preceding)
            def check(where, value):
                path = root / "Probe.lean"
                path.write_text(f"import B\nexample : b 0 = {value} := rfl\n")
                subprocess.run(["lean", "-j1", "-DwarningAsError=true", path.name], cwd=root,
                               env=dict(env, LEAN_PATH=str(root / where)), check=True,
                               capture_output=True, text=True)
            materialize("single", "A", a)
            # Copies are not hardlinks into the shared pool.
            (root / "single/A.olean").write_bytes(b"corrupted candidate-local copy")
            for where in ("first", "second"):
                materialize(where, "A", a)
                materialize(where, "B", b, ("A",))
                check(where, 11)
            self.assertEqual((pool.compiled, pool.reused), (2, 3))
            self.assertEqual((root / "first/B.olean").read_bytes(), (root / "second/B.olean").read_bytes())
            # Identical B source cannot reuse an object built against a different A.
            materialize("changed", "A", a.replace(b"+ 1", b"+ 2"))
            materialize("changed", "B", b, ("A",))
            check("changed", 12)
            self.assertEqual((pool.compiled, pool.reused), (4, 3))
            self.assertEqual(calls, ["A", "B", "A", "B"])
            self.assertEqual(modules["A"].path.read_bytes(), a)
            self.assertEqual(modules["B"].path.read_bytes(), b)
            with self.assertRaisesRegex(ValueError, "environment changed"):
                pool.materialize(build, root, dict(env, LEAN_PATH="wrong"), root / "wrong",
                                 modules["A"], a)
            # A corrupt cached artifact fails closed rather than becoming evidence.
            entry, _ = next(iter(pool.entries.values()))
            (entry / "A.olean").write_bytes(b"corrupt pool")
            with self.assertRaisesRegex(ValueError, "cached baseline artifacts changed"):
                materialize("corrupt", "A", a)

    def test_failed_compile_and_options(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            env = dict(os.environ, LEAN_PATH=str(root))
            pool = BaselinePool(root / "pool", root, str(root))
            module = SimpleNamespace(name="A", path=root / "A.lean", options=())
            def fail(root, env, scratch, module, source):
                (scratch / "A.olean").write_bytes(b"partial")
                raise ValueError("compile failed")
            with self.assertRaisesRegex(ValueError, "compile failed"):
                pool.materialize(fail, root, env, root / "failed", module, b"source")
            self.assertFalse(pool.entries)
            self.assertFalse((root / "pool/0").exists())
            def fake(root, env, scratch, module, source):
                (scratch / "A.olean").write_bytes(b"object")
            pool.materialize(fake, root, env, root / "one", module, b"source")
            module.options = ("-DwarningAsError=true",)
            pool.materialize(fake, root, env, root / "two", module, b"source")
            self.assertEqual((pool.compiled, pool.reused), (2, 0))


if __name__ == "__main__":
    unittest.main()
