import unittest
from tempfile import TemporaryDirectory
from pathlib import Path
from unittest.mock import patch
import subprocess
import json
import io
import zipfile
from girtools import policy, receipts, gate, config
from lean_verification import certificates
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
        self.assertTrue(inspection_required(["packages/lean-verification/src/lean_verification/lean/Inspect.lean"]))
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

    def test_operational_config_delta(self):
        before = config.CONFIG_PATH.read_text()
        after = before + "\n# operational comment\n"
        paths = [config.CONFIG_NAME]
        self.assertEqual(self.mode(paths, before, after), "static")
        import re
        changed = re.sub(r"(?m)^jobs = (\d+)$",
                         lambda m: "jobs = " + str(1 if int(m[1]) != 1 else 2), before)
        self.assertNotEqual(before, changed)
        self.assertEqual(self.mode(paths, before, changed), "static")
        self.assertEqual(self.mode(paths + ["GIR/Algebra/A.lean"], before, changed), "focused")
        self.assertEqual(self.mode(paths + ["scripts/girtools/config.py"], before, changed), "full")
        runner = config.load()["ci"]["runner"]
        alternate = next(r for r in config.SCHEMA["ci"]["runner"] if r != runner)
        self.assertEqual(self.mode(paths, before, before.replace(runner, alternate)), "full")
        for invalid in ("", "[broken", before + "\n[extra]\nskip = true\n",
                        re.sub(r"(?m)^jobs = \d+$", "jobs = 0", before)):
            self.assertEqual(self.mode(paths, before, invalid), "full")
        self.assertEqual(self.mode(paths, "", before), "full")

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
                ("static", "full", "focused", "reused", "deferred", ""), states, states, states):
            with self.subTest(mode=mode, scope=scope, full=full, incremental=incremental):
                result = scope == "success" and expected.get(mode) == (full, incremental)
                self.assertEqual(gate.accepted(mode, scope, full, incremental, "pull_request"), result)
        self.assertTrue(gate.accepted("reused-pr", "success", "skipped", "skipped", "pull_request"))
        self.assertFalse(gate.accepted("reused-pr", "success", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused-pr", "failure", "skipped", "skipped", "pull_request"))
        self.assertFalse(gate.accepted("reused-pr", "success", "success", "skipped", "pull_request"))
        self.assertTrue(gate.accepted("reused", "success", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "failure", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "success", "success", "skipped", "push"))


    def test_draft_checks_mathematical_changes(self):
        workflow = (Path(__file__).resolve().parents[1] /
                    ".github/workflows/kernel.yml").read_text()
        job = workflow.split("  targeted_lean:\n", 1)[1].split(
            "  compiled_benchmark:\n", 1)[0]
        self.assertIn("qualification_mode == 'deferred'", job)
        detect = job.split("- name: Detect changed mathematical inputs\n", 1)[1].split(
            "      - ", 1)[0]
        self.assertNotIn("if:", detect)
        self.assertIn("id: math", detect)
        check = job.split("- name: Check affected mathematical modules\n", 1)[1].split(
            "      - ", 1)[0]
        self.assertIn("if: steps.math.outputs.changed == 'true'", check)
        self.assertIn("verify.py targets HEAD^1", check)
        self.assertIn("verify.py focused", check)
        self.assertFalse(gate.accepted("deferred", "success", "skipped", "skipped",
                                       "pull_request", "main", "success"))

    def test_stacked_inspector_changes_do_not_require_mathematical_rebuild(self):
        import os
        import textwrap
        workflow = (Path(__file__).resolve().parents[1] /
                    ".github/workflows/kernel.yml").read_text()
        job = workflow.split("  targeted_lean:\n", 1)[1].split(
            "  compiled_benchmark:\n", 1)[0]
        def step(name):
            return job.split("- name: " + name + "\n", 1)[1].split("      - ", 1)[0]
        self.assertIn("qualification_mode == 'targeted' && steps.inspection.outputs.changed == 'true'",
                      step("Check actual imported environment inspectors"))
        self.assertIn("verify.py inspector-test", step("Check actual imported environment inspectors"))
        math = textwrap.dedent(step("Detect changed mathematical inputs").split("run: |\n", 1)[1])
        inspection = textwrap.dedent(step("Detect changed inspection tooling").split("run: |\n", 1)[1])
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                subprocess.run(["git", *args], cwd=root, check=True, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
            def commit(path, text):
                source = root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_text(text)
                git("add", path)
                git("commit", "-qm", path)
            git("init", "-q")
            git("config", "user.name", "Fixture")
            git("config", "user.email", "fixture@example.invalid")
            commit("README.md", "baseline")
            def detect(script, mode):
                output = root / "output"
                output.write_text("")
                subprocess.run(["bash", "-e", "-c", script], cwd=root, check=True,
                               env=dict(os.environ, QUALIFICATION_MODE=mode, GITHUB_OUTPUT=str(output)))
                return output.read_text().strip()
            commit("packages/lean-verification/src/lean_verification/lean/Inspect.lean", "-- inspector")
            self.assertEqual(detect(math, "targeted"), "changed=false")
            self.assertEqual(detect(inspection, "targeted"), "changed=true")
            self.assertEqual(detect(math, "deferred"), "changed=true")
            commit("GIR/Example.lean", "theorem ok : True := trivial")
            self.assertEqual(detect(math, "targeted"), "changed=true")
            commit("lean-release-lock.toml", "# changed toolchain identity")
            self.assertEqual(detect(math, "targeted"), "changed=true")

    def test_targeted_is_not_main_qualification(self):
        self.assertTrue(gate.accepted("targeted", "success", "skipped", "skipped",
                                      "pull_request", "integration", "success"))
        for event, base, result in (("pull_request", "main", "success"),
                                    ("pull_request", "", "success"),
                                    ("push", "integration", "success"),
                                    ("pull_request", "integration", "failure"),
                                    ("pull_request", "integration", "skipped")):
            self.assertFalse(gate.accepted("targeted", "success", "skipped", "skipped",
                                           event, base, result))
        self.assertFalse(gate.accepted("targeted", "failure", "skipped", "skipped",
                                       "pull_request", "integration", "success"))
        self.assertFalse(gate.accepted("full", "success", "skipped", "skipped",
                                       "pull_request", "main", "success"))

    def test_selected_job_must_succeed(self):
        from itertools import product
        states = ("success", "skipped", "failure", "cancelled")
        expected = {"static": ("skipped", "skipped"),
                    "full": ("success", "skipped"),
                    "focused": ("skipped", "success")}
        for mode, scope, full, incremental in product(
                ("static", "full", "focused", "reused", "deferred", ""), states, states, states):
            with self.subTest(mode=mode, scope=scope, full=full, incremental=incremental):
                result = scope == "success" and expected.get(mode) == (full, incremental)
                self.assertEqual(gate.accepted(mode, scope, full, incremental, "pull_request"), result)
        self.assertTrue(gate.accepted("reused-pr", "success", "skipped", "skipped", "pull_request"))
        self.assertFalse(gate.accepted("reused-pr", "success", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused-pr", "failure", "skipped", "skipped", "pull_request"))
        self.assertFalse(gate.accepted("reused-pr", "success", "success", "skipped", "pull_request"))
        self.assertTrue(gate.accepted("reused", "success", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "failure", "skipped", "skipped", "push"))
        self.assertFalse(gate.accepted("reused", "success", "success", "skipped", "push"))


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.base, self.head, self.tree = "a"*40, "b"*40, "c"*40
        self.run = {"id": 12, "run_attempt": 1, "path": ".github/workflows/kernel.yml",
                    "event": "pull_request", "head_sha": self.head,
                    "head_repository": {"full_name": "example/repo"},
                    "status": "completed", "conclusion": "success"}
        self.receipt = certificates.certificate("qualification",
            dict(commit="d"*40, base=self.base, head=self.head, tree=self.tree),
            dict(mode="focused", run_id=12, attempt=1))
        self.jobs = [{"name": "kernel", "status": "completed", "conclusion": "skipped"},
                     {"name": "incremental", "status": "completed", "conclusion": "success"},
                     {"name": "GIR verification", "status": "completed", "conclusion": "success"}]

    def changed(self, **fields):
        record = {**self.receipt, "subject": dict(self.receipt["subject"]),
                  "evidence": dict(self.receipt["evidence"])}
        for key, value in fields.items():
            if key in record["subject"]:
                record["subject"][key] = value
            elif key in record["evidence"]:
                record["evidence"][key] = value
            else:
                record[key] = value
        return record

    def matches(self, receipt=None, run=None, jobs=None, required="focused"):
        return receipts.matches(self.receipt if receipt is None else receipt,
                                self.run if run is None else run,
                                self.jobs if jobs is None else jobs,
                                self.base, self.head, self.tree, required)

    def archive(self, receipt=None, name="qualification.json"):
        out = io.BytesIO()
        with zipfile.ZipFile(out, "w") as z:
            z.writestr(name, json.dumps(self.receipt if receipt is None else receipt))
        return out.getvalue()

    def test_exact_evidence(self):
        self.assertTrue(self.matches())
        self.assertFalse(self.matches(required="full"))
        for key, wrong in [("tree", "e"*40), ("base", "e"*40), ("head", "e"*40),
                           ("schema", 1), ("commit", ""), ("attempt", 2), ("run_id", 99)]:
            self.assertFalse(self.matches(receipt=self.changed(**{key: wrong})))
        for key, wrong in [("path", ".github/workflows/complexity-focused.yml"),
                           ("event", "push"), ("conclusion", "failure"),
                           ("status", "in_progress")]:
            self.assertFalse(self.matches(run={**self.run, key: wrong}))
        for i in range(3):
            self.assertFalse(self.matches(jobs=[j for k, j in enumerate(self.jobs) if i != k]))
            self.assertFalse(self.matches(jobs=[{**j, "conclusion": "failure"} if i == k else j
                                                for k, j in enumerate(self.jobs)]))
        full_jobs = [{**j, "conclusion": ("success" if j["name"] == "kernel" else "skipped")}
                     if j["name"] != "GIR verification" else j for j in self.jobs]
        self.assertTrue(self.matches(receipt=self.changed(mode="full"),
                                     jobs=full_jobs, required="full"))

    def test_emission_uses_stable_name_and_metadata(self):
        for schema, attempt in ((certificates.SCHEMA, 1), (certificates.SCHEMA, 2),
                                (certificates.SCHEMA + 1, 1)):
            with self.subTest(schema=schema, attempt=attempt), TemporaryDirectory() as tmp:
                output = Path(tmp) / "qualification.json"
                actions_output = Path(tmp) / "github-output"
                with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "pull_request",
                                              "GITHUB_RUN_ID": "12",
                                              "GITHUB_RUN_ATTEMPT": str(attempt),
                                              "GITHUB_OUTPUT": str(actions_output)}), \
                     patch("sys.argv", ["receipts", "focused", "--out", str(output)]), \
                     patch.object(certificates, "SCHEMA", schema), \
                     patch.object(receipts, "git", side_effect=[
                         self.receipt["subject"]["commit"] + " " + self.base + " " + self.head, self.tree]):
                    receipts.main()
                self.assertEqual(json.loads(output.read_text()),
                                 self.changed(schema=schema, attempt=attempt))
                self.assertEqual(actions_output.read_text(), "artifact_name=gir-qualification\n")

    def test_archive(self):
        self.assertEqual(receipts.decode_receipt(self.archive()), self.receipt)
        for blob in [self.archive(name="../qualification.json"),
                     self.archive(self.changed(schema=1)),
                     self.archive({"oversize": "x"*9000}),
                     self.archive([]), self.archive({**self.receipt, "extra": True}),
                     self.archive(self.changed(schema=2)),
                     self.archive(self.changed(kind="module"))]:
            with self.assertRaises(ValueError):
                receipts.decode_receipt(blob)

    def lookup(self, answers):
        with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "push",
                                      "GITHUB_REF": "refs/heads/main",
                                      "GITHUB_REPOSITORY": "example/repo"}):
            with patch.object(receipts, "git", side_effect=["commit " + self.base + " " + self.head, self.tree, self.head]), \
                 patch.object(receipts, "api", side_effect=answers) as api:
                result = receipts.find_merge_receipt(self.base, "commit", "focused")
                self.assertIn("actions/workflows/kernel.yml/runs?", api.call_args_list[0].args[1])
                return result

    def artifacts(self, name="gir-qualification"):
        return json.dumps({"artifacts": [{"name": name, "expired": False, "id": 42}]}).encode()

    def test_successful_merge_lookup(self):
        answers = [json.dumps({"workflow_runs": [self.run]}).encode(), self.artifacts(),
                   self.archive(), json.dumps({"jobs": self.jobs}).encode()]
        self.assertEqual(self.lookup(answers), self.receipt)

    def test_unavailable_candidate_does_not_hide_valid_receipt(self):
        stale = {**self.run, "id": 11}
        listing = json.dumps({"workflow_runs": [stale, self.run]}).encode()
        self.assertEqual(self.lookup([listing, self.artifacts(), OSError("stale receipt"),
                                      self.artifacts(), self.archive(),
                                      json.dumps({"jobs": self.jobs}).encode()]), self.receipt)

    def test_obsolete_receipts_are_not_authoritative(self):
        listing = json.dumps({"workflow_runs": [self.run]}).encode()
        self.assertIsNone(self.lookup([listing, self.artifacts("unrelated-artifact")]))
        self.assertIsNone(self.lookup([listing, self.artifacts(),
                                       self.archive(self.changed(schema=1))]))

    def test_stale_attempt_under_canonical_name_is_rejected(self):
        run = {**self.run, "run_attempt": 2}
        listing = json.dumps({"workflow_runs": [run]}).encode()
        jobs = json.dumps({"jobs": self.jobs}).encode()
        self.assertIsNone(self.lookup([listing, self.artifacts(), self.archive(), jobs]))
        current = self.changed(attempt=2)
        self.assertEqual(self.lookup([listing, self.artifacts(), self.archive(current), jobs]), current)

    def test_branch_update_receipt_requires_exact_parent_and_tree(self):
        updated = "e"*40
        parts = updated + " " + self.head + " " + self.base
        with patch.object(receipts, "git", side_effect=[parts, self.tree]), patch.object(
                receipts, "find_qualified_receipt", return_value=self.receipt) as lookup:
            self.assertEqual(receipts.find_branch_update_receipt(
                "example/repo", self.base, updated, self.tree, "focused",
                previous=self.head), self.receipt)
            lookup.assert_called_once_with("example/repo", self.head, self.tree,
                                           "focused", base=self.base)
        for parents, actual_tree, previous in [
            (parts, "f"*40, self.head),
            (updated + " " + self.base + " " + self.head, self.tree, self.head),
            (parts, self.tree, "f"*40),
            (updated + " " + self.head, self.tree, self.head),
        ]:
            with patch.object(receipts, "git", side_effect=[parents, actual_tree]), patch.object(
                    receipts, "find_qualified_receipt") as lookup:
                self.assertIsNone(receipts.find_branch_update_receipt(
                    "example/repo", self.base, updated, self.tree, "focused",
                    previous=previous))
                lookup.assert_not_called()

    def test_no_reuse_for_unqualified_push(self):
        with patch.dict("os.environ", {"GITHUB_EVENT_NAME": "push",
                                      "GITHUB_REF": "refs/heads/main",
                                      "GITHUB_REPOSITORY": "example/repo"}):
            with patch.object(receipts, "git", return_value="commit wrong head"), patch.object(receipts, "api") as api:
                self.assertIsNone(receipts.find_merge_receipt(self.base, "commit", "focused"))
                api.assert_not_called()
        self.assertIsNone(self.lookup(OSError("unavailable")))


if __name__ == "__main__":
    unittest.main()
