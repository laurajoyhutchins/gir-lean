import tempfile
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import unittest
from girtools.acceptance import TAGS, REQUIRED, ACCEPTANCE, ROOTS, read_inventory, summarize, pruning_candidates
from girtools.project import Project

class InventoryTest(unittest.TestCase):
    def fixture(self):
        roots = ROOTS
        decls = REQUIRED | set(roots.values()) | {"GIR.Unused.foo"}
        rows = ["schema\t3"]
        for n in sorted(decls):
            rows.append(f"decl\t{n.rsplit('.', 1)[0]}\t{n}\ttheorem")
        for tag in sorted(TAGS):
            ns = REQUIRED | {roots[tag]} if tag in {"acceptance", "existence"} else {roots[tag]}
            rows += [f"root\t{tag}\t{roots[tag]}"]
            rows += [f"node\t{tag}\t{n}" for n in sorted(ns)]
            rows += [f"summary\t{tag}\t{len(ns)}\t{len(ns)}\tpropext"]
        return "\n".join(rows) + "\n"
    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "input.tsv"
            p.write_text(self.fixture())
            with redirect_stdout(StringIO()):
                summarize(*read_inventory(p), Path(tmp) / "out")
            report = (Path(tmp) / "out" / "report.md").read_text()
            self.assertIn("Outside acceptance closure: 2 declarations", report)
            self.assertIn("GIR.Unused", report)
    def test_source_candidates_are_not_deletion_authorizations(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name, source in {
                "GIR.lean": "import GIR.Core\n",
                "GIR/Core.lean": "",
                "GIRTests.lean": "import GIR\nimport GIR.Supplement\n",
                "GIR/Supplement.lean": "",
                "vendor/OAI.lean": "",
                "research/contract/RawCounter.lean": "import GIR\n",
                "research/contract/Old.lean": "import RawCounter\n",
                "lakefile.lean": "lean_lib GIRAcceptanceProbe where\n  roots := #[`RawCounter]\n",
            }.items():
                p = root / name
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(source)
            p = Project(root)
            catalog = {"GIR.Core.required": ("GIR.Core", "theorem"),
                       "GIR.Core.extra": ("GIR.Core", "theorem"),
                       "GIR.Supplement.extra": ("GIR.Supplement", "theorem")}
            rows = {r["module"]: r for r in pruning_candidates(
                p, catalog, {"acceptance": {"GIR.Core.required"}})}
            self.assertEqual(rows["GIR.Core"]["category"], "declaration-review")
            self.assertEqual(rows["GIR.Supplement"]["category"], "supplemental-or-test-dependency")
            self.assertEqual(rows["Old"]["category"], "unregistered-research")
            self.assertIsNone(rows["Old"]["acceptance"])
            self.assertEqual(rows["GIR.Core"]["outside_acceptance"], 1)

    def test_missing_root_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "input.tsv"
            p.write_text(self.fixture().replace("node\tmachine\t" + ACCEPTANCE + "theMachine\n", ""))
            with self.assertRaises(ValueError):
                read_inventory(p)
    def test_wrong_root_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "input.tsv"
            p.write_text(self.fixture().replace(
                "root\tmachine\t" + ROOTS["machine"],
                "root\tmachine\t" + ROOTS["acceptance"]))
            with self.assertRaisesRegex(ValueError, "unexpected root declaration names"):
                read_inventory(p)

    def test_unexpected_axiom_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "input.tsv"
            p.write_text(self.fixture().replace("\tpropext\n", "\tsorryAx\n"))
            with self.assertRaises(ValueError):
                read_inventory(p)

if __name__ == "__main__":
    unittest.main()
