"""Differential checks of the native Lake-built core against the current host."""
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import unittest

PACKAGE = Path(__file__).resolve().parents[1] / "packages/lean-verification"
sys.path.insert(0, str(PACKAGE / "src"))
from lean_verification.graph import topological_order
from lean_verification.replay_cache import valid_receipt, receipt, EvidenceBank
from lean_verification.certificates import SCHEMA
from tempfile import TemporaryDirectory
from unittest.mock import patch
import hashlib

BIN = Path(os.environ.get("LEAN_VERIFICATION_NATIVE",
                          str(PACKAGE / ".lake/build/bin/lean-verification-plan")))


def call(request, ok=True):
    result = subprocess.run([str(BIN)], input=json.dumps(request) + "\n",
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if ok:
        if result.returncode:
            raise AssertionError(result.stdout + result.stderr)
        return json.loads(result.stdout)
    if not result.returncode:
        raise AssertionError("native verifier accepted malformed input")


def trace(graph):
    return [{"key": n, "deps": deps} for n, deps in graph.items()]


class NativeCore(unittest.TestCase):
    def test_autonomous_native_qualification(self):
        # Invoke the compiled executable itself, not the Python package CLI.
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            def run(*args):
                subprocess.run(args, cwd=root, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            def write(name, value):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(value)
            def commit():
                run("git", "add", ".")
                run("git", "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                    "commit", "-qm", "fixture")
            run("git", "init", "-q")
            write(".gitignore", ".lake/\n")
            write("lean-toolchain", (PACKAGE / "lean-toolchain").read_text())
            write("lakefile.toml", 'name = "native_fixture"\ndefaultTargets = ["Example"]\n[[lean_lib]]\nname = "Example"\n')
            write("Example.lean", "import Example.Basic\nimport Example.Other\ntheorem answer : f 1 = 2 := rfl\n")
            write("Example/Basic.lean", "def f (n : Nat) := n + 1\n")
            write("Example/Other.lean", "theorem other : True := trivial\n")
            run("lake", "update")
            commit()
            def qualify(mode="incremental"):
                result = subprocess.run([str(BIN), "qualify", str(root), mode],
                    cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return json.loads(result.stdout)["verification"]
            cold = qualify()
            self.assertEqual((cold["fresh_modules"], cold["reused_modules"]), (3, 0))
            warm = qualify()
            self.assertEqual((warm["fresh_modules"], warm["reused_modules"]), (0, 3))
            self.assertEqual(warm["obligations"]["transitive-axioms"], "reused")
            write("Example/Basic.lean", "def f (n : Nat) := 1 + n\n")
            commit()
            edit = qualify()
            self.assertEqual((edit["fresh_modules"], edit["reused_modules"]), (2, 1))
            full = qualify("full")
            self.assertEqual((full["fresh_modules"], full["reused_modules"]), (3, 0))
            self.assertEqual(full["coverage"]["reused"], 0)
            write("Example/Basic.lean", "axiom bad : False\ndef f (n : Nat) := 1 + n\n")
            commit()
            request = dict(operation="qualify", root=str(root), mode="incremental")
            call(request, ok=False)
            write("Example/Basic.lean", "def f (n : Nat) := 1 + n\n")
            write("Outside.lean", "theorem hidden : True := trivial\n")
            commit()
            call(request, ok=False)

    def test_native_batch_lookup_keys_and_retention(self):
        from lean_verification.replay_cache import digest, module_keys, ReplayCache
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            writable, foreign = root / "bank", root / "foreign"
            writable.mkdir()
            foreign.mkdir()
            records = {"A": {"imports": [], "text": "é"}, "B": {"imports": ["A"]}}
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                keys = module_keys("ctx", records, ["A", "B"])
                EvidenceBank(foreign).publish(keys["A"], "module", "A", {"A.olean": b"checked"})
                EvidenceBank(writable).publish(keys["B"], "module", "B", {"B.olean": b"checked"})
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": str(BIN)}):
                self.assertEqual(module_keys("ctx", records, ["A", "B"]), keys)
                cache = ReplayCache(writable, keys, PACKAGE / "src/lean_verification/lean/ReplayPlan.lean",
                                    evidence_from=[foreign], history_limit=0)
                self.assertEqual(cache.valid, {"A", "B"})
                self.assertEqual(cache.origins, {"A": foreign, "B": writable})
                extra = digest("history")
                cache.bank.publish(extra, "obligation", "old", {"output.txt": b"old"})
                cache.bank.active.remove(extra)
                cache.bank.prune()
                self.assertFalse((writable / extra).exists())
                self.assertTrue((writable / keys["B"]).exists())
                self.assertTrue((foreign / keys["A"]).exists())
                (foreign / keys["A"] / "A.olean").write_bytes(b"tampered")
                bad = ReplayCache(writable, keys, PACKAGE / "src/lean_verification/lean/ReplayPlan.lean",
                                  evidence_from=[foreign])
                self.assertEqual(bad.missing, {"A"})

    def test_native_watch_respects_reference_lock(self):
        from lean_verification.live import LiveVerifier, exclusive
        with TemporaryDirectory() as tmp:
            service = LiveVerifier(Path(tmp), environment={"lean": "test"})
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": str(BIN)}):
                with exclusive(service.directory / "watch.lock"):
                    with self.assertRaisesRegex(RuntimeError, "another live verifier"):
                        service.watch_native(once=True)

    def test_native_stable_capture(self):
        from lean_verification.live import stable_capture
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            source = root / "A.lean"
            source.write_text("def a := 1\n")
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            subprocess.run(["git", "-C", str(root), "-c", "user.name=Fixture",
                            "-c", "user.email=fixture@example.invalid", "commit", "-qm", "base"], check=True)
            source.write_bytes(b"edited\0binary")
            source.chmod(0o755)
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                reference = stable_capture(root, {"lean": "test"})
            stage = root.parent / (root.name + "-stage")
            stage.mkdir()
            try:
                observed = call(dict(operation="live-capture", root=str(root),
                                     environment={"lean": "test"}, stage=str(stage)))
                self.assertEqual(observed["key"], reference.key)
                self.assertEqual(observed["manifest"]["files"], reference.manifest)
                self.assertEqual((stage / "A.lean").read_bytes(), source.read_bytes())
            finally:
                import shutil
                shutil.rmtree(stage)

    def test_native_live_workspace_isolation(self):
        from lean_verification.live import stable_capture
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "source"
            root.mkdir()
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args])
            git("init", "-q")
            (root / ".gitignore").write_text(".lake/\n")
            (root / "A.lean").write_text("def a := 1\n")
            (root / "lake-manifest.json").write_text('{"packages":[]}')
            git("add", ".")
            git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                "commit", "-qm", "base")
            (root / "A.lean").write_text("def a := 2\n")
            snapshot = stable_capture(root, {"lean": "test"})
            stage = Path(tmp) / "stage"
            stage.mkdir()
            for name, (_, data) in snapshot.files.items():
                (stage / name).write_bytes(data)
            request = dict(operation="live-prepare", root=str(root),
                           directory=".lake/private", stage=str(stage),
                           head=snapshot.head, snapshot=snapshot.key, files=snapshot.manifest)
            call(dict(request, directory="outside"), ok=False)
            self.assertFalse((root / "outside").exists())
            revision = call(request)
            workspace = root / ".lake/private/worktree"
            self.assertEqual((workspace / "A.lean").read_text(), "def a := 2\n")
            self.assertEqual(git("rev-parse", "HEAD").decode().strip(), snapshot.head)
            self.assertNotEqual(revision, snapshot.head)
            self.assertIn(b"def a := 2", git("diff"))
            dep = dict(operation="live-dependencies", root=str(root), directory=".lake/private")
            self.assertEqual(call(dep), "prepared")
            self.assertEqual(call(dep), "reused")
            # Rejected redirected worktree and modified staged data.
            redirected = root / ".lake/redirected"
            redirected.mkdir()
            (redirected / "worktree").symlink_to(root, target_is_directory=True)
            call(dict(request, directory=".lake/redirected"), ok=False)
            (stage / "A.lean").write_text("tampered")
            call(request, ok=False)
            self.assertEqual((workspace / "A.lean").read_text(), "def a := 2\n")
            self.assertEqual((root / "A.lean").read_text(), "def a := 2\n")

    def test_native_live_policy(self):
        for same in (False, True):
            for evidence in (False, True):
                for retry in (False, True):
                    for phase in ("idle", "failed", "checking", "qualified", "interrupted"):
                        self.assertEqual(call(dict(operation="live-decision", action="status",
                                                   same=same, evidence=evidence, phase=phase)),
                                         "pending" if not same or (phase == "qualified" and not evidence) else phase)
                        self.assertEqual(call(dict(operation="live-decision", action="skip",
                                                   same=same, evidence=evidence, retry=retry, phase=phase)),
                                         same and not retry and (phase == "failed" or evidence))
        for elapsed in (0, 29999, 30000, 30001):
            self.assertEqual(call(dict(operation="live-decision", action="poll", changed=False,
                                       elapsed_ms=elapsed, probe_ms=30000)), elapsed >= 30000)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "status.json"
            data = {"schema": 1, "phase": "qualified", "verification": {"seconds": 0.125}}
            self.assertTrue(call(dict(operation="live-state", path=str(path), data=data)))
            self.assertEqual(json.loads(path.read_text()), data)
            call(dict(operation="live-state", path=str(path), data={**data, "phase": "bad"}), ok=False)
            self.assertEqual(json.loads(path.read_text()), data)

    def test_native_final_publication_gate(self):
        from lean_verification.replay_cache import digest
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "bank"
            payload = root / "payload"
            payload.write_text("checked")
            key = digest("A")
            data = {"context": "pinned", "roots": [], "artifacts": {}}
            row = dict(bank=str(bank), key=key, kind="obligation", name="audit",
                       required=["output.txt"], allowed=["output.txt"],
                       payloads={"output.txt": str(payload)})
            request = dict(operation="finalize", bank=str(bank), required=[key],
                           receipts=[], trace=trace({key: []}), fresh=True,
                           publications=[row], retained=[], bank_keys=[key],
                           preparation=dict(path=str(root / "prep.json"), data=data))
            call(dict(request, receipts=[key]), ok=False)
            # Reused keys cannot be published as freshly checked payloads.
            call(dict(request, fresh=False, receipts=[key]), ok=False)
            # The protocol cannot supply a different required list from the trace.
            call(dict(request, required=[digest("different")]), ok=False)
            call(dict(request, trace=trace({key: ["missing"]})), ok=False)
            call(dict(request, publications=[dict(row, key=digest("other"))]), ok=False)
            call(dict(request, publications=[]), ok=False)
            self.assertFalse(bank.exists())
            self.assertFalse((root / "prep.json").exists())
            self.assertEqual(call(request), {"required": 1, "fresh": 1, "reused": 0})
            self.assertEqual((bank / key / "output.txt").read_text(), "checked")
            self.assertEqual(call(dict(request, fresh=False, receipts=[key],
                                       publications=[], retained=[key])),
                             {"required": 1, "fresh": 0, "reused": 1})
            # Reuse from a read-only bank is a checked transfer, not fresh evidence.
            dest = root / "dest"
            transferred = dict(row, bank=str(dest), origin=str(bank))
            transfer = dict(request, bank=str(dest), fresh=False, receipts=[key],
                            publications=[transferred])
            payload.write_text("changed")
            call(transfer, ok=False)
            self.assertFalse(dest.exists())
            payload.write_text("checked")
            call(dict(transfer, receipts=[]), ok=False)
            call(dict(transfer, publications=[dict(transferred, origin=str(dest))]), ok=False)
            self.assertEqual(call(transfer), {"required": 1, "fresh": 0, "reused": 1})
            self.assertEqual((dest / key / "output.txt").read_text(), "checked")
            self.assertEqual((bank / key / "output.txt").read_text(), "checked")
            self.assertEqual(call(dict(operation="identity", value=data)), digest(data))
            output = call(dict(operation="obligation-command", command=sys.executable,
                               args=["-c", "print('checked')"], cwd=str(root)))
            self.assertEqual(output, "checked\n")
            call(dict(operation="obligation-command", command=sys.executable,
                      args=["-c", "raise SystemExit(1)"], cwd=str(root)), ok=False)

    def test_manifest_assembly_and_preparation_codec(self):
        from lean_verification.replay_cache import digest
        from lean_verification.external import read_receipt, write_receipt
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            paths = ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
                     "A.lean", "é😀.txt"]
            for p in paths:
                (root / p).write_text(p)
            env = {"runtime": ["é😀\n\t\"\\", 1760000000000000123, -10, None, True, False]}
            request = dict(operation="manifest", root=str(root), tracked=paths,
                           inventory=paths, environment=env)
            result = call(request)
            files = {p: hashlib.sha256(p.encode()).hexdigest() for p in paths}
            self.assertEqual(result["files"], files)
            self.assertEqual(result["source"], ["A.lean"])
            self.assertEqual(result["source_key"], digest({"A.lean": files["A.lean"]}))
            self.assertEqual(result["tool_key"], digest({
                "files": {p: files[p] for p in paths if p != "A.lean"}, "runtime": env}))
            request["scope"] = dict(source=["A.lean"], tools=["lean-toolchain"], replay=["A.lean"])
            scoped = call(request)
            self.assertEqual(set(scoped["files"]), {"A.lean", "lean-toolchain"})
            self.assertEqual(scoped["source_key"], result["source_key"])
            self.assertEqual(scoped["tool_key"], digest({
                "files": {"lean-toolchain": files["lean-toolchain"]}, "runtime": env}))
            # Reordering a scope or file inventory does not change identity.
            reordered = dict(request, tracked=list(reversed(paths)),
                             inventory=list(reversed(paths)))
            self.assertEqual(call(reordered), scoped)
            # Source and tool mutations invalidate exactly their own identities.
            (root / "A.lean").write_text("changed source")
            edited = call(request)
            self.assertNotEqual(edited["source_key"], scoped["source_key"])
            self.assertEqual(edited["tool_key"], scoped["tool_key"])
            (root / "lean-toolchain").write_text("changed tool")
            edited_tool = call(request)
            self.assertEqual(edited_tool["source_key"], edited["source_key"])
            self.assertNotEqual(edited_tool["tool_key"], edited["tool_key"])
            changed_env = dict(request, environment={"runtime": ["different"]})
            self.assertNotEqual(call(changed_env)["tool_key"], edited_tool["tool_key"])
            (root / "A.lean").unlink()
            call(request, ok=False)
            data = {"context": "pinned", "roots": ["A"], "artifacts": {
                "p/.lake/build/lib/lean/A.olean": {
                    "stamp": [1, 2, 33188, 4, 1760000000000000123, -10],
                    "sha256": "a"*64}}, "headers": {"é😀": {"imports": ["A"]}}}
            path = root / "preparation.json"
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                write_receipt(path, data)
                reference = path.read_bytes()
            self.assertEqual(call(dict(operation="read-preparation", path=str(path))), data)
            self.assertTrue(call(dict(operation="write-preparation", path=str(path), data=data)))
            self.assertEqual(path.read_bytes(), reference)
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                self.assertEqual(read_receipt(path), data)
            record = json.loads(path.read_text())
            record["evidence"]["data"]["roots"].append("B")
            path.write_text(json.dumps(record))
            self.assertIsNone(call(dict(operation="read-preparation", path=str(path))))
            self.assertEqual(list(root.glob(".stage-*")), [])

    def test_native_external_closure_identities(self):
        from lean_verification.replay_cache import digest
        graph = {"C": ["Init"], "B": ["A", "Init"], "A": ["Init"]}
        objects = {n: ["dep", {".olean": digest(n), ".ir.sig": digest(n + "ir")}]
                   for n in graph}
        request = dict(operation="closure-identities", context=digest("context"),
                       graph=graph, objects=objects, core=["Init"], roots=["B", "C"])
        def reference():
            keys = {}
            for n in topological_order({n: [d for d in ds if d != "Init"] for n, ds in graph.items()}):
                keys[n] = digest([request["context"], n, objects[n],
                                  [(d, keys.get(d, "core:" + d)) for d in graph[n]]])
            return {n: keys[n] for n in request["roots"]}
        # Canonical bytes must remain identical for nested objects, Unicode,
        # escaped strings, booleans, null and signed integers.
        objects["A"].append({"é😀": ["line\nquote\"slash\\", True, None, -17],
                             "z": {"b": 2, "a": 1}})
        first = call(request)
        self.assertEqual(first, reference())
        # Neither map insertion order nor root request order changes a key.
        reversed_request = dict(request, graph=dict(reversed(list(graph.items()))),
                                objects=dict(reversed(list(objects.items()))),
                                roots=list(reversed(request["roots"])))
        self.assertEqual(call(reversed_request), first)
        # Import order is intentionally bound to the existing hash format.
        graph["B"].reverse()
        self.assertEqual(call(request), reference())
        self.assertNotEqual(call(request)["B"], first["B"])
        graph["B"].reverse()
        objects["A"][1][".olean"] = digest("changed")
        second = call(request)
        self.assertEqual(second, reference())
        self.assertNotEqual(first["B"], second["B"])
        self.assertEqual(first["C"], second["C"])
        graph["A"] = ["B"]
        call(request, ok=False)
        graph["A"] = ["Missing"]
        call(request, ok=False)

    def test_native_external_observation(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            dep = root / ".lake/packages/p"
            dep.mkdir(parents=True)
            subprocess.run(["git", "init", "-q", str(dep)], check=True)
            (dep / "P.lean").write_text("def p := 1\n")
            subprocess.run(["git", "-C", str(dep), "add", "."], check=True)
            subprocess.run(["git", "-C", str(dep), "-c", "user.name=Fixture",
                            "-c", "user.email=fixture@example.invalid", "commit", "-qm", "fixture"], check=True)
            rev = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True).strip()
            (root / "lake-manifest.json").write_text(json.dumps({
                "packagesDir": ".lake/packages", "packages": [
                    {"name": "p", "type": "git", "rev": rev}]}))
            from lean_verification.build import observe_dependencies
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                reference = observe_dependencies(root)
            self.assertEqual(call(dict(operation="packages", root=str(root))), reference)
            (dep / "P.lean").write_text("def p := 2\n")
            self.assertFalse(call(dict(operation="packages", root=str(root)))["p"]["clean"])
            self.assertTrue(call(dict(operation="prepare-external", root=str(root), roots=[])))
            call(dict(operation="prepare-external", root=str(root), roots=["../bad"]), ok=False)

    def test_native_inventory_and_headers(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            data = {"A.lean": b"/- nested /- comment -/ -/\nimport Lean\ndef a := 1\n",
                    "B.lean": b"module\npublic import A\nmeta import Lean\n",
                    ".gitignore": b".lake/\n"}
            for name, content in data.items():
                (root / name).write_bytes(content)
            subprocess.run(["git", "-C", str(root), "add", "."], check=True)
            (root / ".lake").mkdir()
            (root / ".lake" / "ignored.lean").write_text("ignored")
            observed = call(dict(operation="inventory", root=str(root), hosted=False,
                                 skip=[".git", ".lake"]))
            self.assertEqual(set(observed["tracked"]), set(data))
            self.assertEqual(set(observed["inventory"]), set(data))
            hashes = call(dict(operation="hashes", root=str(root), paths=list(data)))
            self.assertEqual(hashes, {n: hashlib.sha256(v).hexdigest() for n, v in data.items()})
            headers = call(dict(operation="headers", sources=[
                dict(name=n, source=data[n].decode()) for n in ("A.lean", "B.lean")]))
            self.assertEqual(headers, {"A.lean": ["Lean"], "B.lean": ["A", "Lean"]})
            details = call(dict(operation="header-details", sources=[
                dict(name="body", source=data["A.lean"].decode()),
                dict(name="module", source=data["B.lean"].decode()),
                dict(name="umbrella", source="import /- comment -/ A\n/- trailing -/\n"),
                dict(name="doc", source="/-! docs -/\nimport A\n"),
                dict(name="prelude", source="prelude\nimport A\n")]))
            self.assertEqual(details, {
                "body": {"imports": ["Lean"], "umbrella": False},
                "module": {"imports": ["A", "Lean"], "umbrella": False},
                "umbrella": {"imports": ["A"], "umbrella": True},
                "doc": {"imports": [], "umbrella": False},
                "prelude": {"imports": ["A"], "umbrella": False},
            })
            call(dict(operation="header-details", sources=[dict(name="broken", source="import ???\n")]), ok=False)
            call(dict(operation="headers", sources=[dict(name="broken", source="import \n")]), ok=False)
            (root / "extra").write_text("untracked")
            call(dict(operation="inventory", root=str(root), hosted=False, skip=[".git", ".lake"]), ok=False)
            (root / "extra").unlink()
            (root / "redirect").symlink_to(root / "A.lean")
            call(dict(operation="hashes", root=str(root), paths=["redirect"]), ok=False)
            call(dict(operation="hashes", root=str(root), paths=["../escape"]), ok=False)

    def test_native_scheduler_actual_lean(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            out = root / "out"
            src.mkdir()
            out.mkdir()
            (src / "A.lean").write_text("def a : Nat := 2\n")
            (src / "B.lean").write_text("import A\ntheorem b : a = 2 := rfl\n")
            (src / "C.lean").write_text("def c : Nat := 3\n")
            def job(name, deps):
                return dict(key=name, deps=deps, weight=1000, mode="fresh",
                            source=str(src / (name + ".lean")), source_root=str(src),
                            options=["-DwarningAsError=true"],
                            target=str(out / (name + ".olean")))
            rows = [job("B", ["A"]), job("C", []), job("A", [])]
            with patch.dict(os.environ, {"LEAN_PATH": str(out)}):
                done = call(dict(operation="replay", workers=2, jobs=rows))
                self.assertEqual(set(done), {"A", "B", "C"})
                self.assertLess(done.index("A"), done.index("B"))
                self.assertTrue(all((out / (name + ".olean")).is_file() for name in done))
                # A failed prerequisite cannot release its consumer.
                for f in out.iterdir():
                    f.unlink()
                (src / "A.lean").write_text("theorem bad : False := by trivial\n")
                call(dict(operation="replay", workers=2, jobs=rows), ok=False)
                self.assertFalse((out / "B.olean").exists())
                # Even a successful Lean process with an admission is rejected.
                (src / "A.lean").write_text("theorem bad : False := by sorry\n")
                rows[-1]["options"] = []
                call(dict(operation="replay", workers=1, jobs=rows), ok=False)
                self.assertFalse((out / "B.olean").exists())
                call(dict(operation="replay", workers=0, jobs=rows), ok=False)
                rows[-1]["deps"] = ["B"]
                call(dict(operation="replay", workers=2, jobs=rows), ok=False)

    def test_native_evidence_roundtrip(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            bank = root / "bank"
            key = "a"*64
            source = root / "binary payload"
            content = bytes(range(256))*400
            source.write_bytes(content)
            h = hashlib.sha256(content).hexdigest()
            self.assertEqual(call({"operation": "hash", "path": str(source)}), h)
            request = dict(bank=str(bank), key=key, kind="module", name="A",
                           required=["A.olean"], allowed=["A.olean", "A.ir"])
            def native(operation, **extra):
                return call(dict(request, operation=operation, **extra))
            self.assertIsNone(native("lookup"))
            files = native("publish", payloads={"A.olean": str(source)})
            self.assertEqual(files, {"A.olean": h})
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                reference = EvidenceBank(bank)
                self.assertEqual(reference.lookup(key, "module", "A", {"A.olean"},
                                                  {"A.olean", "A.ir"}), (bank, files))
                reference.publish("b"*64, "module", "B", {"B.olean": content})
            self.assertEqual(call(dict(request, operation="lookup", key="b"*64,
                                      name="B", required=["B.olean"], allowed=["B.olean"])),
                             {"B.olean": h})
            dest = root / "restore"
            self.assertTrue(native("restore", files=files, destination=str(dest)))
            self.assertEqual((dest / "A.olean").read_bytes(), content)
            # Failed publication leaves the previous qualified entry intact.
            call(dict(request, operation="publish",
                      payloads={"A.olean": str(root / "missing")}), ok=False)
            self.assertEqual(native("lookup"), files)
            entry = bank / key
            receipt_path = entry / "receipt.json"
            original = receipt_path.read_text()
            self.assertEqual(json.loads(original), receipt(key, "module", "A", files))
            receipt_path.write_text(original.replace('"schema":3', '"schema":1,"schema":3'))
            self.assertIsNone(native("lookup"))
            with patch.dict(os.environ, {"LEAN_VERIFICATION_NATIVE": ""}):
                self.assertIsNone(EvidenceBank(bank).lookup(
                    key, "module", "A", {"A.olean"}, {"A.olean", "A.ir"}))
            receipt_path.write_text(original)
            self.assertEqual(native("lookup"), files)
            (entry / "extra").write_text("unexpected")
            self.assertIsNone(native("lookup"))
            (entry / "extra").unlink()
            (entry / "A.olean").write_bytes(b"corrupt")
            self.assertIsNone(native("lookup"))
            call(dict(request, operation="restore", files=files,
                      destination=str(root / "bad-restore")), ok=False)
            (entry / "A.olean").unlink()
            (entry / "A.olean").symlink_to(source)
            self.assertIsNone(native("lookup"))
            native("publish", payloads={"A.olean": str(source)})
            self.assertEqual(native("lookup"), files)
            blocked = root / "blocked"
            blocked.mkdir()
            (blocked / "A.olean").symlink_to(root / "not-created")
            call(dict(request, operation="restore", files=files,
                      destination=str(blocked)), ok=False)
            self.assertFalse((root / "not-created").exists())
            self.assertEqual(list(bank.glob(".stage-*")), [])

    def test_existing_plan_and_composition(self):
        req = {"required": ["A", "B", "C"], "receipts": ["B"],
               "trace": trace({"A": [], "B": ["A"], "C": ["B"]})}
        self.assertEqual(call(req), ["A", "C"])
        req["trace"][1]["deps"] = ["C"]
        call(req, ok=False)
        req["trace"] = trace({"A": [], "C": [], "B": []})
        call(req, ok=False)

    def test_graph_and_invalidation_differential(self):
        rng = random.Random(20261214)
        for size in (1, 3, 8, 20, 50):
            names = [str(i) for i in range(size)]
            graph = {n: [d for d in names[:i] if rng.randrange(4) == 0]
                     for i, n in enumerate(names)}
            items = list(graph.items())
            rng.shuffle(items)
            graph = dict(items)
            order = call({"operation": "topological", "trace": trace(graph)})
            self.assertEqual(set(order), set(graph))
            self.assertEqual(len(order), len(graph))
            seen = set()
            for n in order:
                self.assertTrue(set(graph[n]) <= seen)
                seen.add(n)
            for changed in (names[:1], names[::3], []):
                dirty = set(changed)
                for n in topological_order(graph):
                    if dirty.intersection(graph[n]):
                        dirty.add(n)
                native = call({"operation": "invalidate", "trace": trace(graph), "changed": changed})
                self.assertEqual(set(native), dirty)
        for graph in ({"A": ["B"]}, {"A": ["B"], "B": ["A"]}, {"A": ["A"]}):
            call({"operation": "topological", "trace": trace(graph)}, ok=False)
        call({"operation": "topological", "trace": [{"key": "A", "deps": []}]*2}, ok=False)
        call({"operation": "invalidate", "trace": trace({"A": []}), "changed": ["B"]}, ok=False)

    def test_receipt_metadata_differential(self):
        key = "0"*64
        good = receipt(key, "module", "A", {"A.olean": "a"*64})
        cases = [good, {**good, "schema": 1}, {**good, "schema": 2},
                 {**good, "subject": {**good["subject"], "name": "B"}},
                 {**good, "extra": None}, {**good, "evidence": {"files": {}}},
                 {**good, "evidence": {"files": {"A.olean": "BAD"}}},
                 {**good, "evidence": {"files": {"A.olean": "a"*64, "surplus": "b"*64}}},
                 {**good, "kind": "qualification"}, {**good, "schema": True}, None]
        for meta in cases:
            request = {"operation": "receipt", "expected_schema": SCHEMA, "meta": meta, "key": key,
                       "kind": "module", "name": "A", "required": ["A.olean"],
                       "allowed": ["A.olean", "A.ir"]}
            expected = valid_receipt(meta, key, "module", "A", {"A.olean"}, {"A.olean", "A.ir"})
            self.assertEqual(call(request), expected)


if __name__ == "__main__":
    unittest.main()
