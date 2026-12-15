"""Exercise the actual inventory exporter on a small imported environment."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from girtools.inspection import render
from lean_verification.inspection import TEMPLATE
from declaration_inventory import classify
FIXTURE = """import External
namespace GIR
inductive Tree where
  | leaf : Nat → Tree
private def hidden : Nat := 2
def size : Tree → Nat
  | .leaf n => n + hidden
theorem size_leaf (n : Nat) : size (.leaf n) = n + hidden := rfl
end GIR
namespace UnrelatedNamespace
def ownedByModule : Nat := 3
end UnrelatedNamespace
"""


class StatementInventory(unittest.TestCase):
    def test_unified_anti_unifier(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "AntiUnify.lean").write_bytes(TEMPLATE.with_name("AntiUnify.lean").read_bytes())
            fixture = Path(__file__).resolve().parent / "fixtures/AntiUnifySmoke.lean"
            (root / "Smoke.lean").write_bytes(fixture.read_bytes())
            env = dict(os.environ, LEAN_PATH=str(root))
            for command in (["lean", "-o", "AntiUnify.olean", "AntiUnify.lean"],
                            ["lean", "Smoke.lean"]):
                result = subprocess.run(command, cwd=root, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_imported_environment(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "GIR").mkdir()
            (root / "External.lean").write_text("namespace GIR\ndef excluded : Nat := 1\nend GIR\n")
            (root / "GIR/Probe.lean").write_text(FIXTURE)
            env = dict(os.environ, LEAN_PATH=str(root))
            for module in ("External", "GIR/Probe"):
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            (root / "Inventory.lean").write_text(render("statements", ["GIR.Probe"], ["GIR.Probe"]))
            result = subprocess.run(["lean", "Inventory.lean"], cwd=root, env=env,
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            by_name = {row["name"]: row for row in rows}
            self.assertEqual(len(rows), len(by_name))
            self.assertEqual(by_name["GIR.Tree"]["kind"], "inductive")
            self.assertEqual(by_name["GIR.Tree.leaf"]["kind"], "constructor")
            self.assertEqual(by_name["GIR.Tree.rec"]["kind"], "recursor")
            self.assertEqual(by_name["GIR.size_leaf"]["kind"], "theorem")
            self.assertIn("GIR.size", by_name["GIR.size_leaf"]["type"])
            self.assertIn("UnrelatedNamespace.ownedByModule", by_name)
            self.assertNotIn("GIR.excluded", by_name)
            roles = {"GIR/Probe.lean": {"size_leaf": "lemma", "size": "executable construction"}}
            classified, errors = classify(rows, roles)
            self.assertEqual(errors, [])
            classified = {row["name"]: row for row in classified}
            self.assertEqual(classified["GIR.size_leaf"]["role"], "lemma")
            self.assertEqual(classified["GIR.size"]["role"], "executable construction")
            self.assertEqual(classified["GIR.Tree.rec"]["role"], "recursor")
            # Private names, wrong kernel kinds, and ambiguous suffixes cannot
            # silently satisfy an editorial role.
            _, errors = classify(rows, {"GIR/Probe.lean": {"hidden": "specification",
                                                           "size": "theorem"}})
            self.assertEqual(len(errors), 2)
            duplicate = dict(by_name["GIR.size_leaf"], name="Other.size_leaf")
            _, errors = classify([*rows, duplicate], roles)
            self.assertEqual(len(errors), 1)
            self.assertIn("found 2", errors[0])
            self.assertTrue(all(row["module"] == "GIR.Probe" for row in rows))
            self.assertTrue(any(row["privateName"] and row["name"].endswith(".hidden")
                                for row in rows))


    def test_consolidation_across_modules(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "External": "def externalCopy (n : Nat) := n + 1\n",
                "First": """import External
def first (n : Nat) := n + 1
def left (n : Nat) := n + 2
def wrapLeft (n : Nat) := first n
def commonLeft (n : Nat) := Nat.add (first n) 17
theorem firstProof (n : Nat) : n = n := rfl
def polyFirst.{u} (α : Type u) (a : α) := a
def sameModule (x : Nat) := x + 1
axiom extraAssumption : True ∧ True
theorem assumedAnd : True ∧ True := extraAssumption
""",
                "Second": """import First
def second (x : Nat) := x + 1
def right (x : Nat) := x + 3
def wrapRight (x : Nat) := second x
def commonRight (x : Nat) := Nat.add (second x) 17
theorem secondProof (x : Nat) : x = x := Eq.refl x
def polySecond.{v} (β : Type v) (b : β) := b
theorem provedAnd : True ∧ True := ⟨trivial, trivial⟩
""",
            }
            env = dict(os.environ, LEAN_PATH=str(root))
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            entry = root / "Discover.lean"
            entry.write_text(render("consolidation", ["First", "Second"],
                                    ["First", "Second"]), encoding="utf-8")
            def collect():
                result = subprocess.run(["lean", entry.name], cwd=root, env=env,
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
            rows = collect()
            self.assertEqual(rows, collect())
            header, *groups = rows
            self.assertEqual(header["kind"], "consolidation-report")
            self.assertTrue(header["advisory"])
            self.assertEqual(header["modules"], ["First", "Second"])
            exact = [{m["name"] for m in g["members"]} for g in groups
                     if g["kind"] == "structural-match"]
            shapes = [{m["name"] for m in g["members"]} for g in groups
                      if g["kind"] == "local-constant-shape"]
            for pair in ({"first", "second"}, {"firstProof", "secondProof"},
                         {"polyFirst", "polySecond"}):
                self.assertTrue(any(pair <= group for group in exact), (pair, exact))
            self.assertFalse(any({"left", "right"} <= group for group in exact))
            self.assertFalse(any({"wrapLeft", "wrapRight"} <= group for group in exact))
            self.assertTrue(any({"wrapLeft", "wrapRight"} <= group for group in shapes))
            self.assertTrue(all(m["module"] in {"First", "Second"}
                                for g in groups for m in g["members"]))
            self.assertFalse(any(m["name"] == "externalCopy"
                                 for g in groups for m in g["members"]))
            first = next(m for g in groups if g["kind"] == "structural-match"
                         for m in g["members"] if m["name"] == "first")
            self.assertGreaterEqual(first["directUsersInScope"], 1)
            entry.write_text(render("consolidation", ["First", "Second"],
                                    ["First", "Second"], propose=True), encoding="utf-8")
            proposed = collect()
            self.assertTrue(proposed[0]["propose"])
            self.assertEqual(proposed, collect())
            replacements = {r["target"]: r for g in proposed[1:]
                            if g["kind"] == "structural-match"
                            for r in g["proposal"]["replacements"]}
            for target, representative in (("second", "first"),
                                           ("secondProof", "firstProof"),
                                           ("polySecond", "polyFirst")):
                self.assertEqual(replacements[target]["status"], "kernel-checked")
                self.assertEqual(replacements[target]["replacement"], representative)
            self.assertEqual(replacements["sameModule"]["status"], "not-verified")
            self.assertIn("same-module", replacements["sameModule"]["reason"])
            self.assertEqual(replacements["provedAnd"]["status"], "not-verified")
            self.assertIn("axiom", replacements["provedAnd"]["reason"])
            def proposal_for(*members):
                return next(g["proposal"] for g in proposed[1:]
                            if g["kind"] == "local-constant-shape"
                            and set(members) <= {m["name"] for m in g["members"]})
            accepted = proposal_for("commonLeft", "commonRight")
            self.assertEqual(accepted["status"], "kernel-checked")
            self.assertEqual(len(accepted["wrappers"]), 2)
            self.assertEqual(proposal_for("wrapLeft", "wrapRight")["status"],
                             "not-verified")
            self.assertNotIn("estimatedBodyNodeSavings", accepted)

    def test_typed_application_clustering(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            first = """def alpha (n : Nat) := Nat.add (Nat.succ n) 17
def cycleA (n : Nat) := Nat.mul n 2
def via (n : Nat) := cycleA n
def polyA.{u} (α : Type u) (a b : α) : List α := [a,a,b]
"""
            second = """import First
def beta (n : Nat) := Nat.add (Nat.succ n) 23
def cycleB (n : Nat) := Nat.mul (via n) 3
def polyB.{v} (α : Type v) (a b : α) : List α := [a,b,b]
""" + "".join(f"def bulk{i:02} (n : Nat) := Nat.sub n {i}\n" for i in range(10))
            env = dict(os.environ, LEAN_PATH=str(root))
            for module, source in (("First", first), ("Second", second)):
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
            entry = root / "Discover.lean"
            entry.write_text(render("consolidation", ["First", "Second"],
                                    ["First", "Second"], propose=True), encoding="utf-8")

            def collect():
                result = subprocess.run(["lean", "-DwarningAsError=true", entry.name],
                                        cwd=root, env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                return result.stdout

            output = collect()
            self.assertEqual(output, collect())
            header, *rows = map(json.loads, output.splitlines())
            self.assertEqual(header["applicationGroups"], 5)
            self.assertEqual(header["oversizedApplicationBuckets"], 1)
            groups = {tuple(m["name"] for m in g["members"]): g["proposal"]
                      for g in rows if g["kind"] == "typed-application"}
            self.assertEqual(groups["alpha", "beta"]["status"], "kernel-checked")
            self.assertEqual(groups["cycleA", "cycleB"]["status"], "not-verified")
            self.assertIn("depends on an original", groups["cycleA", "cycleB"]["reason"])
            poly = groups["polyA", "polyB"]
            self.assertEqual(poly["status"], "kernel-checked")
            self.assertEqual(poly["universeParameters"], ["u"])
            self.assertEqual(poly["captures"], 3)
            for indices in (range(8), range(7, 10)):
                group = tuple(f"bulk{i:02}" for i in indices)
                self.assertEqual(groups[group]["status"], "kernel-checked")
                self.assertEqual(len(groups[group]["wrappers"]), len(group))


    def test_generated_declarations_are_not_consolidation_candidates(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Generated.lean").write_text("""import Lean
structure R where
  value : Nat
  next : Nat → Nat

def recursive : Nat → Nat
  | 0 => 0
  | n+1 => recursive n + 1

def left (n : Nat) := Nat.add (Nat.succ n) 17
def right (n : Nat) := Nat.add (Nat.succ n) 23
""", encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", "Generated.olean", "Generated.lean"],
                           cwd=root, env=env, check=True, capture_output=True, text=True)
            entry = root / "Discover.lean"
            entry.write_text(render("consolidation", ["Generated"], ["Generated"], propose=True),
                             encoding="utf-8")
            result = subprocess.run(["lean", "-j1", "-DwarningAsError=true", entry.name],
                                    cwd=root, env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            header, *groups = map(json.loads, result.stdout.splitlines())
            self.assertGreater(header["visibleDeclarations"], header["eligibleDeclarations"])
            self.assertEqual([(g["kind"], [m["name"] for m in g["members"]], g["proposal"]["status"])
                              for g in groups], [("typed-application", ["left", "right"], "kernel-checked")])


    def test_demand_discovery_and_checked_sink(self):
        from lean_verification.inspection import render as render_shared
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "DemandProducer": """def width (n : Nat) := List.replicate n ()
def threshold (n : Nat) := 3 ^ n
namespace Schedule
abbrev Params := Nat × List Unit × Nat
def parameters (n m : Nat) : Params := (m, width n, n)
def threshold (p : Params) : Nat := 3 ^ p.2.1.length
def isDirect (p : Params) : Bool := decide (p.1 < threshold p)
def retrieve (p : Params) : List Unit := p.2.1
end Schedule
""",
                "DemandConsumer": """import DemandProducer
namespace Probe
def begin (p : Nat × List Unit) : Nat := if p.1 < 10 then 0 else p.2.length
def prep (n : Nat) := begin (n, width n)
def direct (n : Nat) := n < threshold n
def zeros (xs : List Unit) : List Nat := xs.map (fun _ => 0)
def keys (n : Nat) := (List.range n).filter (fun x => x < 3)
def sink (n : Nat) : Nat := let w := width n; if n < 10 then 0 else w.length
def both (n : Nat) : Nat := let w := width n; if n < 10 then w.length else w.length + 1
def condUse (n : Nat) : Nat := let w := width n; if w.isEmpty then 0 else w.length
def generic {α : Type} (b : Bool) (f : Unit → α) (a : α) : α := let x := f (); if b then x else a
structure Parameters where
  n : Nat
  payload : List Unit × Nat
  flag : Bool
def nested (p : Parameters) : Nat := if p.n < 10 then p.payload.2 else p.payload.1.length
def alias (p : Parameters) := nested p
def projected (p : Parameters) := p.payload.2
opaque opaqueUse : Parameters → Nat
def unknown (p : Parameters) : Nat := if p.flag then opaqueUse p else p.n
def widthGuard (p : Nat × List Unit) : Nat := if p.1 < p.2.length then 0 else p.2.length
def prepCurrent (n : Nat) := widthGuard (n, width n)
def card (p : Parameters) := (p.payload.1.map (fun _ => 7)).length
def empty (p : Parameters) := p.payload.1.isEmpty
def full (p : Parameters) := p.payload.1
def sizeDirect (n : Nat) := (List.replicate n true).length
def sizeAlias (n : Nat) := (width n).length
def sizeMapped (n : Nat) := ((List.range n).map Nat.succ).length
def emptyAlias (n : Nat) := (width n).isEmpty
def guardWithWidth (n m : Nat) : Nat := let w := width n; if m < w.length then 0 else w.length
def mixed (n : Nat) : Nat × List Unit := let w := width n; (w.length, w)
open Schedule
def start (p : Params) : Sum Nat (List Unit) := if isDirect p then .inl p.2.2 else .inr (retrieve p)
def run (n m : Nat) := start (parameters n m)
def sharedRun (n m : Nat) := let p := parameters n m; start p
end Probe
""",
            }
            env = dict(os.environ, LEAN_PATH=str(root))
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                               cwd=root, env=env, check=True, capture_output=True, text=True)
            entry = root / "Discover.lean"

            def collect(targets=()):
                entry.write_text(render_shared("demand", list(sources), list(sources),
                                               targets=targets), encoding="utf-8")
                result = subprocess.run(["lean", "-DwarningAsError=true", entry.name],
                                        cwd=root, env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                header, *rows = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
                self.assertEqual(header["kind"], "demand-report")
                self.assertTrue(header["advisory"])
                self.assertEqual(header["candidateDeclarations"], len(rows))
                return header, {row["name"]: row for row in rows}

            header, rows = collect()
            self.assertEqual((header, rows), collect())
            for name, kind in (("width", "replication"), ("Probe.zeros", "constant-map"),
                               ("Probe.direct", "bounded-comparison"), ("Probe.keys", "filtered-materialization"),
                               ("Probe.prep", "branch-argument-materialization")):
                self.assertIn(kind, [f["kind"] for f in rows[name]["findings"]])
            for name in ("Probe.sink", "Probe.generic"):
                self.assertEqual(rows[name]["sunkLets"], 1)
                self.assertEqual(rows[name]["proposal"]["status"], "kernel-checked")
            for name in ("Probe.both", "Probe.condUse"):
                self.assertEqual(rows[name]["sunkLets"], 0)
                self.assertIsNone(rows[name]["proposal"])
            def demand(name, branch):
                return rows["Probe." + name]["fieldDemand"]["branch"][branch]

            def uses(name, branch):
                return [(u["argument"], u["path"]) for u in demand(name, branch)["uses"]]

            self.assertEqual(uses("begin", "guard"), [(0, ["Prod.0"])])
            self.assertEqual(uses("begin", "then"), [])
            self.assertEqual(uses("begin", "else"), [(0, ["Prod.1"])])
            for name in ("nested", "alias"):
                self.assertEqual(uses(name, "guard"), [(0, ["Probe.Parameters.0"])])
                self.assertEqual(uses(name, "then"), [(0, ["Probe.Parameters.1", "Prod.1"])])
                self.assertEqual(uses(name, "else"), [(0, ["Probe.Parameters.1", "Prod.0"])])
            self.assertEqual(uses("unknown", "then"), [(0, [])])
            self.assertEqual(demand("unknown", "then")["unexpanded"], ["Probe.opaqueUse"])
            self.assertEqual(rows["Probe.projected"]["fieldDemand"]["all"]["uses"],
                             [{"argument": 0, "path": ["Probe.Parameters.1", "Prod.1"]}])
            self.assertIn("List.replicate", demand("prep", "else")["materializers"])
            for branch in ("guard", "then"):
                self.assertEqual(demand("prep", branch)["materializers"], [])
                self.assertFalse(demand("prep", branch)["truncated"])
            self.assertIn("List.replicate", demand("prepCurrent", "guard")["materializers"])
            self.assertIn("List.replicate", demand("prepCurrent", "else")["materializers"])
            self.assertEqual(demand("prepCurrent", "then")["materializers"], [])
            for name, mode in (("card", "cardinality"), ("empty", "emptiness"), ("full", "full")):
                self.assertEqual(rows["Probe." + name]["fieldDemand"]["all"]["observations"],
                                 [{"argument": 0, "path": ["Probe.Parameters.1", "Prod.0"], "mode": mode}])
            for name in ("sizeAlias", "sizeDirect", "sizeMapped", "emptyAlias",
                         "guardWithWidth", "mixed", "card"):
                self.assertEqual(rows["Probe." + name]["observationProposal"]["status"],
                                 "kernel-checked")
            self.assertIsNone(rows["Probe.full"]["observationProposal"])
            self.assertEqual(rows["Probe.mixed"]["observationProposal"]["value"],
                             "fun n => (n, width n)")
            self.assertEqual(rows["Probe.guardWithWidth"]["observationProposal"]["value"],
                             "fun n m => if m < n then 0 else n")
            for name in ("prep", "prepCurrent", "run", "sharedRun"):
                self.assertEqual(rows["Probe." + name]["observationProposal"]["status"],
                                 "kernel-checked")
            candidate = rows["Probe.run"]["observationProposal"]
            self.assertIn("m < 3 ^ n", candidate["value"])
            self.assertIn("then Sum.inl n else Sum.inr (Schedule.retrieve (Schedule.parameters n m))",
                          candidate["value"])
            self.assertEqual(rows["Probe.sharedRun"]["observationProposal"], candidate)
            self.assertNotIn("width", rows["Probe.prep"]["observationProposal"]["value"])
            for name in ("unknown", "widthGuard"):
                self.assertIsNone(rows["Probe." + name]["observationProposal"])
            target_header, target_rows = collect(("DemandConsumer",))
            self.assertEqual(target_header["targets"], ["DemandConsumer"])
            self.assertNotIn("width", target_rows)
            self.assertEqual(target_rows["Probe.prep"], rows["Probe.prep"])
            self.assertEqual(target_rows["Probe.direct"], rows["Probe.direct"])
            with self.assertRaises(ValueError):
                render_shared("demand", list(sources), list(sources), targets=("Missing",))


if __name__ == "__main__":
    unittest.main()
