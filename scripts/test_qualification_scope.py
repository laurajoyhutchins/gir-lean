import unittest
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest.mock import patch
import subprocess
import json
import io
import zipfile
from girtools import policy, receipts, gate
from girtools.policy import classify, execution_part, requires_kernel, inspection_required

def decision(paths, before="", after=""):
    return requires_kernel(paths, lambda _: (before, after))

class ScopeTests(unittest.TestCase):
    def test_presentation(self):
        self.assertFalse(decision(["README.md", "CITATION.cff", "NOTICE", "blueprint/site/index.html",
                                   ".github/workflows/blueprint.yml", "docs/ci.md"]))
    def test_independent_experiments(self):
        self.assertFalse(decision(["experiments/polynomial.py", "experiments/README.md",
                                   "research/README.md", ".github/workflows/experiments.yml"]))
        self.assertTrue(decision(["experiments/future.lean"]))
        self.assertTrue(decision(["experiments/receipt.json"]))
        self.assertTrue(decision(["research/contract/FrozenContract.lean"]))
        self.assertTrue(decision(["research/typed-assignment-compiler/native-tests.log"]))
        self.assertTrue(decision(["GIR/Contract/Specification.lean"]))
    def test_proof_and_unknown(self):
        for path in ["GIR.lean", "GIR/Counting/X.lean", "vendor/SOURCES.json",
                     "research/contract/FrozenContract.lean", "lake-manifest.json",
                     "lean-toolchain", "scripts/check.sh", ".github/actions/setup-lean/action.yml",
                     "blueprint/checks/check_declarations.py", "docs/verification/receipt.json",
                     "docs/milestones/proof.md", "unknown", "blueprint/site/new.lean"]:
            with self.subTest(path=path):
                self.assertTrue(decision(["README.md", path]))
    def test_manuscript_link_changes(self):
        path = ["blueprint/src/chapters/example.tex"]
        self.assertFalse(decision(path, r"Old \lean{A,B}", r"New \lean{B,A}"))
        self.assertTrue(decision(path, r"\lean{A}", r"\lean{B}"))
        self.assertTrue(decision(path, r"\lean{A}", ""))
    def test_routing_vs_execution(self):
        before = "name: Kernel\non: push\npermissions:\n  contents: read\nconcurrency:\n  group: a\n  cancel-in-progress: true\njobs:\n  kernel:\n    if: old\n    runs-on: ubuntu-24.04\n    steps:\n      - run: lake build\n"
        after = "name: Kernel\non: push\npermissions:\n  contents: read\njobs:\n  scope:\n    runs-on: ubuntu-24.04\n  kernel:\n    needs: scope\n    if: new\n    concurrency:\n      group: a\n    runs-on: ubuntu-24.04\n    steps:\n      - run: lake build\n"
        path = [".github/workflows/kernel.yml"]
        self.assertEqual(execution_part(before), execution_part(after))
        self.assertFalse(decision(path, before, after))
        self.assertTrue(decision(path, before, after.replace("lake build", "echo skip")))
        self.assertTrue(decision(path, before, after.replace("contents: read", "contents: write")))
    def test_inspection_routing(self):
        self.assertTrue(inspection_required(["scripts/girtools/inspection.py"]))
        self.assertTrue(inspection_required(["scripts/girtools/lean/Inspect.lean"]))
        self.assertFalse(inspection_required(["GIR/CNF/Basic.lean", "README.md"]))
        self.assertTrue(decision(["scripts/girtools/policy.py"]))

    def test_missing_base_is_full(self):
        self.assertTrue(classify("", "HEAD"))
        self.assertTrue(classify("0"*40, "HEAD"))

class QualificationModeTests(unittest.TestCase):
    def mode(self, paths, old="", new=""):
        return policy.qualification_mode(paths, lambda _: (old, new))

    def test_static_focused_full(self):
        self.assertEqual(self.mode(["README.md", "docs/ci.md", "scripts/README.md", "AGENTS.md"]), "static")
        self.assertEqual(self.mode([".github/workflows/kernel.yml"]), "full")
        for path in ["GIR/Algebra/PolynomialMass.lean",
                     "GIR/Complexity/Composition/PolyTDFSResources.lean",
                     "GIRTests/PolyTContractionCompiler.lean", "GIRTests.lean"]:
            self.assertEqual(self.mode([path]), "focused")
        for path in ["GIR/Contract/Specification.lean", "GIR/CNF/Basic.lean",
                     "GIR/Foundations/Basic.lean",
                     "GIR/Complexity/Composition/PolyTFinalTheorem.lean",
                     "GIR/Complexity/Composition/ContractMachine.lean",
                     "vendor/anthropic/ToTuring/Machine/Host.lean",
                     "lake-manifest.json", "lean-toolchain", "GIR.lean",
                     "scripts/girtools/receipts.py", "unknown"]:
            self.assertEqual(self.mode([path, "GIR/Algebra/A.lean"]), "full")
        self.assertEqual(self.mode(["blueprint/src/chapters/x.tex"], r"\lean{A}", r"\lean{B}"), "focused")

    def test_additive_retirement_table_only(self):
        before = 'acceptance_replacements = {"GIR.A": "GIR.B"}\nvalidate()\n'
        after = before.replace('"GIR.B"}', '"GIR.B", "GIR.C": "GIR.D"}')
        paths = [policy.BOUNDARIES, "GIR/C.lean", "GIR/D.lean"]
        self.assertEqual(self.mode(paths, before, after), "focused")
        self.assertEqual(self.mode(paths, before, after.replace("validate()", "pass")), "full")
        self.assertEqual(self.mode(paths, before, after.replace('"GIR.B"', '"GIR.E"')), "full")
        self.assertEqual(self.mode([policy.BOUNDARIES], before, after), "full")
        self.assertEqual(self.mode(paths, before, before), "full")
        self.assertEqual(self.mode(paths, before, after.replace('"GIR.C"', '"GIR.A"')), "full")

    def test_real_git_delta(self):
        with TemporaryDirectory() as tmp, patch.object(policy, "ROOT", Path(tmp)):
            def git(*args):
                return subprocess.check_output(["git", "-C", tmp, *args], text=True).strip()
            git("init", "-q")
            git("config", "user.email", "test@example.invalid")
            git("config", "user.name", "Test")
            path = Path(tmp) / "README.md"
            path.write_text("base")
            git("add", ".")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            path.write_text("new")
            git("add", ".")
            git("commit", "-qm", "docs")
            self.assertEqual(policy.classify_mode(base, "HEAD"), "static")
            proof = Path(tmp) / "GIR/Algebra/A.lean"
            proof.parent.mkdir(parents=True)
            proof.write_text("theorem ok : True := trivial")
            git("add", ".")
            git("commit", "-qm", "proof")
            self.assertEqual(policy.classify_mode(base, "HEAD"), "focused")
            self.assertEqual(policy.classify_mode("", "HEAD"), "full")
            self.assertEqual(policy.classify_mode("not-a-ref", "HEAD"), "full")


class GateTests(unittest.TestCase):
    def test_selected_job_must_succeed(self):
        from itertools import product
        states = ("success", "skipped", "failure", "cancelled")
        expected = {"static": ("skipped", "skipped"),
                    "full": ("success", "skipped"),
                    "focused": ("skipped", "success")}
        for mode, scope, full, incremental in product(
                ("static", "full", "focused", "reused", ""), states, states, states):
            with self.subTest(mode=mode, scope=scope, full=full, incremental=incremental):
                result = scope == "success" and expected.get(mode) == (full, incremental)
                self.assertEqual(gate.accepted(mode, scope, full, incremental, "pull_request"), result)
        self.assertTrue(gate.accepted("reused", "success", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "failure", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "success", "success", "skipped", "push"))


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.base, self.head, self.tree = "a"*40, "b"*40, "c"*40
        self.run = {"id": 12, "run_attempt": 1, "path": ".github/workflows/complexity-focused.yml",
                    "event": "pull_request", "head_sha": self.head,
                    "head_repository": {"full_name": "example/repo"},
                    "status": "completed", "conclusion": "success"}
        self.receipt = {"schema": 1, "mode": "focused", "run_id": 12, "attempt": 1,
                        "base": self.base, "head": self.head, "tree": self.tree}
        self.jobs = [{"name": "kernel", "status": "completed", "conclusion": "success"}]

    def matches(self, receipt=None, run=None, jobs=None, required="focused"):
        return receipts.matches(self.receipt if receipt is None else receipt,
                                self.run if run is None else run,
                                self.jobs if jobs is None else jobs,
                                self.base, self.head, self.tree, required)

    def test_exact_evidence(self):
        self.assertTrue(self.matches())
        self.assertFalse(self.matches(required="full"))
        for key, wrong in [("tree", "d"*40), ("base", "d"*40), ("head", "d"*40),
                           ("schema", 0), ("attempt", 2), ("run_id", 99)]:
            self.assertFalse(self.matches(receipt={**self.receipt, key: wrong}))
        for key, wrong in [("path", ".github/workflows/other.yml"), ("event", "push"),
                           ("conclusion", "failure"), ("status", "in_progress")]:
            self.assertFalse(self.matches(run={**self.run, key: wrong}))
        self.assertFalse(self.matches(jobs=[{**self.jobs[0], "conclusion": "skipped"}]))
        self.assertFalse(self.matches(jobs=[]))
        self.assertTrue(self.matches(receipt={**self.receipt, "mode": "full"},
                                     run={**self.run, "path": ".github/workflows/kernel.yml"},
                                     required="full"))

    def test_unified_incremental_job(self):
        run = {**self.run, "path": ".github/workflows/kernel.yml"}
        jobs = [{"name": "kernel", "status": "completed", "conclusion": "skipped"},
                {"name": "incremental", "status": "completed", "conclusion": "success"}]
        self.assertTrue(self.matches(run=run, jobs=jobs))
        self.assertFalse(self.matches(run=run, jobs=jobs, required="full"))
        self.assertFalse(self.matches(run=run, jobs=[{**jobs[1], "conclusion": "skipped"}]))
        self.assertFalse(self.matches(run=run, jobs=self.jobs))

    def test_archive(self):
        def archive(name, value):
            out = io.BytesIO()
            with zipfile.ZipFile(out, "w") as z:
                z.writestr(name, value)
            return out.getvalue()
        self.assertEqual(receipts.decode_receipt(archive("qualification.json",
                                                        json.dumps(self.receipt))), self.receipt)
        for name, value in [("../qualification.json", "{}"), ("qualification.json", "x"*9000),
                            ("qualification.json", "[]")]:
            with self.assertRaises(ValueError):
                receipts.decode_receipt(archive(name, value))

    def test_successful_merge_lookup(self):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as archive:
            archive.writestr("qualification.json", json.dumps(self.receipt))
        answers = [json.dumps({"workflow_runs": []}).encode(),
                   json.dumps({"workflow_runs": [self.run]}).encode(),
                   json.dumps({"artifacts": [{"name": "gir-qualification-1",
                                              "expired": False, "id": 42}]}).encode(),
                   data.getvalue(), json.dumps({"jobs": self.jobs}).encode()]
        with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "push",
                                      "GITHUB_REF": "refs/heads/main",
                                      "GITHUB_REPOSITORY": "example/repo"}):
            with patch.object(receipts, "git", side_effect=["commit " + self.base + " " + self.head, self.tree]), \
                 patch.object(receipts, "api", side_effect=answers):
                self.assertEqual(receipts.find_merge_receipt(self.base, "commit", "focused"), self.receipt)

    def test_unavailable_candidate_does_not_hide_valid_receipt(self):
        data = io.BytesIO()
        with zipfile.ZipFile(data, "w") as archive:
            archive.writestr("qualification.json", json.dumps(self.receipt))
        stale = {**self.run, "id": 11}
        listing = json.dumps({"workflow_runs": [stale, self.run]}).encode()
        artifacts = json.dumps({"artifacts": [{"name": "gir-qualification-1",
                                               "expired": False, "id": 42}]}).encode()
        answers = [OSError("full workflow unavailable"), listing,
                   artifacts, OSError("stale receipt unavailable"),
                   artifacts, data.getvalue(), json.dumps({"jobs": self.jobs}).encode()]
        with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "push",
                                      "GITHUB_REF": "refs/heads/main",
                                      "GITHUB_REPOSITORY": "example/repo"}):
            with patch.object(receipts, "git", side_effect=["commit " + self.base + " " + self.head, self.tree]), \
                 patch.object(receipts, "api", side_effect=answers):
                self.assertEqual(receipts.find_merge_receipt(self.base, "commit", "focused"), self.receipt)

    def test_no_reuse_for_unqualified_push(self):
        with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "push",
                                      "GITHUB_REF": "refs/heads/main",
                                      "GITHUB_REPOSITORY": "example/repo"}):
            with patch.object(receipts, "git", return_value="commit wrong head"), patch.object(receipts, "api") as api:
                self.assertIsNone(receipts.find_merge_receipt(self.base, "commit", "focused"))
                api.assert_not_called()
            with patch.object(receipts, "git", side_effect=["commit " + self.base + " " + self.head, self.tree]), \
                 patch.object(receipts, "api", side_effect=OSError("unavailable")):
                self.assertIsNone(receipts.find_merge_receipt(self.base, "commit", "focused"))


if __name__ == "__main__":
    unittest.main()
