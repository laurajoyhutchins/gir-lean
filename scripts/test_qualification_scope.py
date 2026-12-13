import unittest
from girtools.policy import classify, execution_part, requires_kernel, inspection_required, requires_clean_replay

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

    def test_clean_replay_routing(self):
        def clean(*paths):
            return requires_clean_replay(paths, lambda _: ("", ""))
        self.assertFalse(clean("GIR/Counting/X.lean", "GIRTests/Geographic.lean", "README.md"))
        self.assertFalse(clean("GIR.lean", "GIRTests.lean"))
        for path in ("GIR/Contract/Specification.lean",
                     "GIR/Complexity/Composition/Acceptance.lean",
                     "GIR/Complexity/Composition/PolyTFinalTheorem.lean",
                     "vendor/anthropic/ToTuring/X.lean", "lean-toolchain",
                     "lake-manifest.json", "lakefile.lean", "scripts/girtools/replay.py",
                     ".github/workflows/kernel.yml", "unknown"):
            with self.subTest(path=path):
                self.assertTrue(clean("GIR/Counting/X.lean", path))

    def test_missing_base_is_full(self):
        self.assertTrue(classify("", "HEAD"))
        self.assertTrue(classify("", "HEAD", clean=True))
        self.assertTrue(classify("0"*40, "HEAD"))

if __name__ == "__main__":
    unittest.main()
