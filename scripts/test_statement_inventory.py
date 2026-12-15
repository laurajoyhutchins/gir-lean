"""Exercise the actual inventory exporter on a small imported environment."""
import json
import os
from pathlib import Path
import subprocess
import sqlite3
from contextlib import closing
import tempfile
import unittest

from girtools.inspection import render
from lean_verification.inspection import TEMPLATE, collect, discover
from lean_verification.catalog_analysis import indexed_selection
from lean_verification.declaration_store import ingest, closure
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
    def test_optimizer_self_scan(self):
        import hashlib
        from lean_verification.inspection import OPTIMIZER_MODULES, OPTIMIZER_EXTRA_SCOPES, self_scan
        report = self_scan(Path(__file__).resolve().parent.parent)
        expected = {module: hashlib.sha256(TEMPLATE.with_name(module + ".lean").read_bytes()).hexdigest()
                    for module, _ in OPTIMIZER_MODULES}
        self.assertEqual(report["optimizerSources"], expected)
        self.assertEqual(report["modules"], sorted(expected))
        self.assertTrue(report["advisory"])
        self.assertTrue(report["propose"])
        self.assertGreater(report["visibleDeclarations"], 0)
        self.assertGreater(report["eligibleDeclarations"], 0)
        self.assertGreater(report["privateEligibleDeclarations"], 0)
        self.assertTrue(report["sourceBackedOnly"])
        self.assertEqual([scope["modules"] for scope in report["additionalScopes"]],
                         [[module] for module in OPTIMIZER_EXTRA_SCOPES])
        for scope in report["additionalScopes"]:
            self.assertTrue(scope["sourceBackedOnly"])
            self.assertTrue(scope["advisory"])
            self.assertGreater(scope["eligibleDeclarations"], 0)
            self.assertEqual(scope["optimizerSources"], {
                module: hashlib.sha256(TEMPLATE.with_name(module + ".lean").read_bytes()).hexdigest()
                for module in scope["modules"]})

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
            rows = collect(root, ["GIR.Probe"], "catalog", env=env)
            by_name = {row["name"]: row for row in rows}
            self.assertEqual(len(rows), len(by_name))
            self.assertTrue(all(len(row["references"]) == len(set(row["references"])) for row in rows))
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
            # The same observed rows feed editorial classification and storage.
            path = root / "catalog.sqlite"
            key = ingest(path, ["GIR.Probe"], rows, source_key="fixture", tool_key="fixture")
            with closing(sqlite3.connect(path)) as db, db:
                deps = closure(db, key, "GIR.size_leaf")
                self.assertIn("GIR.size", deps)
                self.assertTrue(any(name.endswith(".hidden") for name in deps))
                self.assertNotIn("GIR.excluded", deps)
                self.assertIn("GIR.size_leaf", closure(db, key, "GIR.size", reverse=True))
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])


    def test_expression_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "IdentityProbe.lean").write_text("""def idA.{u} (α : Type u) (a : α) := a
def idB.{v} (β : Type v) (b : β) := b
def implicitA {n : Nat} := n
def explicitA (n : Nat) := n
def addOne (n : Nat) := n + 1
def addTwo (n : Nat) := n + 2
def aliasOne (n : Nat) := addOne n
def aliasTwo (n : Nat) := addTwo n
axiom assumption : True
theorem proofA : True := True.intro
""", encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-DwarningAsError=true", "-o", "IdentityProbe.olean",
                            "IdentityProbe.lean"], cwd=root, env=env, check=True,
                           capture_output=True, text=True)
            def observe():
                return collect(root, ["IdentityProbe"], "catalog", env=env, identities=True)
            rows = observe()
            self.assertEqual(rows, observe())
            d = {row["name"]: row for row in rows}
            for k in ("typeExpr", "valueExpr"):
                self.assertEqual(d["idA"][k], d["idB"][k])
            self.assertNotEqual(d["implicitA"]["typeExpr"], d["explicitA"]["typeExpr"])
            self.assertNotEqual(d["implicitA"]["valueExpr"], d["explicitA"]["valueExpr"])
            self.assertEqual(d["addOne"]["typeExpr"], d["addTwo"]["typeExpr"])
            self.assertNotEqual(d["addOne"]["valueExpr"], d["addTwo"]["valueExpr"])
            self.assertNotEqual(d["aliasOne"]["valueExpr"], d["aliasTwo"]["valueExpr"])
            self.assertIsNone(d["assumption"]["valueExpr"])
            self.assertIsNotNone(d["proofA"]["valueExpr"])
            path = root / "identity.sqlite"
            one = ingest(path, ["IdentityProbe"], rows, source_key="s", tool_key="t")
            two = ingest(path, ["IdentityProbe"], rows, source_key="s2", tool_key="t")
            self.assertNotEqual(one, two)
            with closing(sqlite3.connect(path)) as db, db:
                self.assertEqual(db.execute("SELECT count(*) FROM expression").fetchone(), (12,))
                self.assertEqual(db.execute("SELECT count(*) FROM declaration_expression").fetchone(), (38,))
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])

    def test_kernel_metadata(self):
        from copy import deepcopy
        from lean_verification.catalog_analysis import compare, profile
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = """inductive Tree (α : Type u) where
  | leaf : α → Tree α
  | branch : Tree α → Tree α → Tree α

def observed (n : Nat) := n + 1
def user (n : Nat) := observed n
abbrev alias := observed
opaque hidden : Nat := 7
axiom assumption : True
theorem fact : True := True.intro
unsafe def unsafeVal : Nat := 0
partial def loop (n : Nat) : Nat := loop (n + 1)
"""
            env = dict(os.environ, LEAN_PATH=str(root))
            modules = ["MetadataProbe"]
            def observe(text):
                (root / "MetadataProbe.lean").write_text(text, encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", "-o", "MetadataProbe.olean",
                                "MetadataProbe.lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
                return collect(root, modules, "catalog", env=env, identities=True)
            before = observe(source)
            after = observe(source + "\nattribute [irreducible] observed\n")
            rows = {r["name"]: r for r in before}
            new = {r["name"]: r for r in after}
            self.assertEqual(rows["observed"]["typeExpr"], new["observed"]["typeExpr"])
            self.assertEqual(rows["observed"]["valueExpr"], new["observed"]["valueExpr"])
            self.assertEqual(rows["observed"]["kernelMetadata"]["reducibility"], "[semireducible]")
            self.assertEqual(new["observed"]["kernelMetadata"]["reducibility"], "[irreducible]")
            self.assertEqual(rows["unsafeVal"]["kernelMetadata"]["safety"], "unsafe")
            self.assertEqual(rows["alias"]["kernelMetadata"]["hints"], ["abbrev"])
            self.assertTrue(rows["Tree"]["kernelMetadata"]["isRec"])
            self.assertEqual(rows["Tree"]["kernelMetadata"]["numParams"], 1)
            rec = rows["Tree.rec"]
            self.assertEqual([r["nfields"] for r in rec["kernelMetadata"]["rules"]], [1, 2])
            self.assertEqual(len(rec["ruleExprs"]), 2)
            self.assertTrue(all(r["universeArity"] == 2 for r in rec["ruleExprs"]))
            dbpath = root / "metadata.sqlite"
            def save(rs, source_key):
                return ingest(dbpath, modules, rs, source_key=source_key, tool_key="t")
            a, b = save(before, "a"), save(after, "b")
            # Deliberately alter only the advisory RHS observation. This is
            # not a valid replacement for an actual kernel reduction rule.
            changed = deepcopy(before)
            next(r for r in changed if r["name"] == "Tree.rec")["ruleExprs"].reverse()
            c = save(changed, "c")
            malformed = deepcopy(before)
            next(r for r in malformed if r["name"] == "Tree.rec")["ruleExprs"].pop()
            with self.assertRaisesRegex(ValueError, "Incomplete recursor reduction rules"):
                save(malformed, "d")
            with closing(sqlite3.connect(dbpath)) as db, db:
                diff = compare(db, a, b)
                self.assertEqual(diff["changed"], {"observed": ["kernel_metadata"]})
                self.assertEqual(diff["observed_dependency_identity_changes"], ["alias", "observed", "user"])
                p = profile(db, a)
                self.assertEqual(p["missing_kernel_metadata"], [])
                rule_ids = p["declarations"]["Tree.rec"]["kernel_metadata"]["rule_expressions"]
                self.assertEqual(len(rule_ids), 2)
                self.assertTrue(all(i in p["expressions"] for i in rule_ids))
                self.assertEqual(db.execute("SELECT count(DISTINCT expression) FROM recursor_rule_expression").fetchone(), (2,))
                self.assertEqual(compare(db, a, c)["changed"], {"Tree.rec": ["kernel_metadata"]})
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])

    def test_compiler_metadata(self):
        from copy import deepcopy
        from lean_verification.catalog_analysis import compare, profile, dependency_identities
        from lean_verification.declaration_store import compiler_references
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = """def fast (n : Nat) : Nat := n + 1
@[implemented_by fast] def observed (n : Nat) : Nat := n + 1
def caller (n : Nat) := observed n
def unrelated (n : Nat) := n
@[inline] def inc (n : Nat) := n + 1
@[specialize 1] def applyFn (f : Nat → Nat) (x : Nat) := f x
@[never_extract] def noExtract (n : Nat) := n
@[extern "lean_probe_external"] opaque foreignFn : Nat → Nat
@[export probe_exported] def exported (n : Nat) := n
def original (n : Nat) := n + 2
def replacement (n : Nat) := n + 2
@[csimp] theorem replaceOriginal : @original = @replacement := rfl
structure Record where
  value : Nat
noncomputable def chosen : Nat := Classical.choice (show Nonempty Nat from ⟨0⟩)
@[implemented_by Nat.succ] def delegated (n : Nat) : Nat := n + 1
"""
            env = dict(os.environ, LEAN_PATH=str(root))
            modules = ["CompilerProbe"]
            def observe(text):
                (root / "CompilerProbe.lean").write_text(text, encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", "-o", "CompilerProbe.olean",
                                "CompilerProbe.lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
                return collect(root, modules, "catalog", env=env, identities=True)
            before = observe(source)
            self.assertEqual(before, collect(root, modules, "catalog", env=env, identities=True))
            after = observe(source.replace("def fast (n : Nat) : Nat := n + 1",
                                           "def fast (n : Nat) : Nat := n + 3")
                            .replace("@[inline] def inc", "@[noinline] def inc"))
            rows = {r["name"]: r for r in before}
            new = {r["name"]: r for r in after}
            def meta(name):
                return rows[name]["compilerMetadata"]
            self.assertEqual(compiler_references(meta("observed")), {"fast"})
            self.assertNotIn("fast", rows["observed"]["references"])
            self.assertEqual(compiler_references(meta("original")), {"replacement", "replaceOriginal"})
            self.assertTrue(meta("replaceOriginal")["csimpTheorem"])
            self.assertEqual(meta("applyFn")["specialize"], [0])
            self.assertTrue(meta("noExtract")["neverExtract"])
            self.assertTrue(meta("chosen")["noncomputable"])
            self.assertEqual(meta("foreignFn")["extern"][0][2], "lean_probe_external")
            self.assertEqual(meta("exported")["export"][-1], "probe_exported")
            self.assertEqual(meta("Record.value")["projection"]["ctor"]["display"], "Record.mk")
            self.assertEqual(meta("inc")["inline"], "inline")
            self.assertEqual(new["inc"]["compilerMetadata"]["inline"], "noinline")
            for field in ("typeExpr", "valueExpr", "kernelMetadata"):
                self.assertEqual(rows["inc"][field], new["inc"][field])
            dbpath = root / "compiler.sqlite"
            def save(rs, source_key):
                return ingest(dbpath, modules, rs, source_key=source_key, tool_key="t")
            a, b = save(before, "a"), save(after, "b")
            legacy = save([{k: v for k, v in r.items() if k != "compilerMetadata"}
                           for r in before], "legacy")
            malformed = deepcopy(before)
            next(r for r in malformed if r["name"] == "observed")["compilerMetadata"]["implementedBy"] = "fast"
            with self.assertRaisesRegex(ValueError, "Malformed compiler reference"):
                save(malformed, "bad")
            with closing(sqlite3.connect(dbpath)) as db, db:
                diff = compare(db, a, b)
                self.assertEqual(diff["changed"], {"fast": ["value_expression"], "inc": ["compiler_metadata"]})
                self.assertEqual(diff["observed_dependency_identity_changes"], ["caller", "fast", "inc", "observed"])
                self.assertEqual(diff["affected_old"], ["fast", "inc"])
                self.assertNotIn("fast", closure(db, a, "observed"))
                self.assertNotIn("Nat.succ", closure(db, a, "delegated"))
                self.assertEqual(db.execute("SELECT name FROM external_boundary WHERE snapshot=? AND name=?",
                                            (a, "Nat.succ")).fetchall(), [("Nat.succ",)])
                self.assertEqual(profile(db, a)["missing_compiler_metadata"], [])
                self.assertEqual(len(profile(db, legacy)["missing_compiler_metadata"]), len(before))
                self.assertIn("unbound_foreign_code", dependency_identities(db, a)["declarations"]["foreignFn"]["coverage_gaps"])
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            initialized = observe(source + "\ninitialize probeRef : IO.Ref Nat ← IO.mkRef 0\ninitialize pure ()\n")
            init = {r["name"]: r["compilerMetadata"] for r in initialized}
            self.assertIsNotNone(init["probeRef"]["regularInit"])
            self.assertTrue(any(m["ioUnitRegularInit"] for m in init.values()))

    def test_lowered_ir(self):
        from copy import deepcopy
        from lean_verification.compiled import inventory
        from lean_verification.lowered_ir import collect_index, compare_index
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "Legacy": """@[noinline] def fast (n : Nat) := n + 1
def caller (n : Nat) := fast n
""",
                "Modern": """module
public section
@[noinline] def modernFast (n : Nat) := n + 1
def modernCaller (n : Nat) := modernFast n
""",
            }
            modules = sorted(sources)
            env = dict(os.environ, LEAN_PATH=str(root))
            def build(module, source):
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
            def observe():
                records = collect(root, modules, "catalog", env=env, identities=True, lowered_ir=True)
                rows = [r for r in records if "recordKind" not in r]
                ir = [r for r in records if "recordKind" in r]
                objects = inventory(root, modules)
                return rows, ir, objects, collect_index(modules, rows, ir, objects)
            for module in modules:
                build(module, sources[module])
            rows, ir, objects, before = observe()
            self.assertEqual(before, observe()[3])
            self.assertEqual(before["modules"]["Legacy"]["format"], "legacy-olean")
            self.assertEqual(before["modules"]["Modern"]["format"], "module-ir")
            self.assertEqual(set(before["modules"]["Modern"]["artifacts"]), {"Modern.ir", "Modern.ir.sig"})
            self.assertEqual(sum(len(m["symbols"]) for m in before["modules"].values()), 8)
            symbols = {s["symbol"]["display"]: s for m in before["modules"].values() for s in m["symbols"]}
            self.assertEqual(symbols["modernCaller"]["declaration"], "modernCaller")
            self.assertEqual([c["display"] for c in symbols["modernCaller"]["calls"]], ["modernFast"])
            self.assertIsNone(symbols["modernCaller._boxed"]["declaration"])
            self.assertEqual([c["display"] for c in symbols["modernCaller._boxed"]["calls"]], ["modernCaller"])
            # Flip one operand omitted by the native pretty-printer in a
            # synthetic observation. This tests the fingerprint, not IR validity.
            modified = deepcopy(ir)
            body = next(r["observation"]["payload"][3] for r in modified
                        if r["recordKind"] == "ir-symbol"
                        and r["observation"]["symbol"]["display"] == "modernCaller._boxed")
            rc = next(i for i in body if i[0] == "dec")
            rc[3] = not rc[3]
            changed = compare_index(before, collect_index(modules, rows, modified, objects))
            self.assertEqual([s["new"]["symbol"]["display"] for s in changed["changed"]],
                             ["modernCaller._boxed"])
            with self.assertRaisesRegex(ValueError, "Incomplete lowered IR module coverage"):
                collect_index(modules, rows, ir[:-1], objects)
            with self.assertRaisesRegex(ValueError, "Missing stored lowered IR artifacts"):
                collect_index(modules, rows, ir, {k: v for k, v in objects.items() if k != "Modern.ir"})
            build("Modern", sources["Modern"].replace("n + 1", "n + 3"))
            after = observe()[3]
            diff = compare_index(before, after)
            self.assertEqual([s["new"]["symbol"]["display"] for s in diff["changed"]], ["modernFast"])
            self.assertEqual(diff["changed_artifact_modules"], ["Modern"])
            self.assertEqual({s["symbol"]["display"] for s in diff["transitive_identity_changes"]},
                             {"modernFast", "modernCaller", "modernFast._boxed", "modernCaller._boxed"})
            self.assertEqual(diff["affected_linked_declarations_new"], ["modernCaller", "modernFast"])
            self.assertEqual(diff["added"], [])
            self.assertEqual(diff["removed"], [])
            self.assertFalse(diff["qualification_evidence"])

    def test_indexed_consolidation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sources = {
                "First": """def first (n : Nat) := n + 1
def alpha (n : Nat) := Nat.add (Nat.succ n) 17
def uniqueType (b : Bool) : Bool := b
def wrap (n : Nat) := first n
theorem proofFirst (n : Nat) : n = n := rfl
""",
                "Second": """import First
def second (x : Nat) := x + 1
def beta (n : Nat) := Nat.add (Nat.succ n) 23
theorem proofSecond (x : Nat) : x = x := Eq.refl x
""",
            }
            env = dict(os.environ, LEAN_PATH=str(root))
            modules = list(sources)
            for module, source in sources.items():
                (root / (module + ".lean")).write_text(source, encoding="utf-8")
                subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean",
                                module + ".lean"], cwd=root, env=env, check=True,
                               capture_output=True, text=True)
            rows = collect(root, modules, "catalog", env=env, identities=True)
            path = root / "catalog.sqlite"
            key = ingest(path, modules, rows, source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, db:
                selection = indexed_selection(db, key, modules, source_key="s", tool_key="t")
            self.assertEqual(selection["eligible"], 8)
            self.assertEqual(len(selection["members"]), 7)
            self.assertNotIn("uniqueType", selection["members"])
            self.assertEqual(selection["members"]["first"], 1)
            full = discover(root, modules, propose=True, env=env)
            indexed = discover(root, modules, propose=True, env=env, selection=selection)
            self.assertEqual(full["groups"], indexed["groups"])
            self.assertEqual(indexed["eligibleDeclarations"], 7)
            self.assertEqual(indexed["snapshotEligibleDeclarations"], 8)
            self.assertFalse(indexed["discoveryComplete"])
            self.assertEqual(indexed["snapshot"], key)
            app = next(g for g in indexed["groups"] if g["kind"] == "typed-application")
            self.assertEqual(app["proposal"]["status"], "kernel-checked")
            self.assertEqual({m["name"] for m in app["members"]}, {"alpha", "beta"})
            with self.assertRaises(RuntimeError):
                discover(root, modules, env=env, selection=dict(selection, members={"unknown": 0}))
            empty = discover(root, modules, env=env, selection=dict(selection, members={}))
            self.assertEqual(empty["groups"], [])
            self.assertEqual(empty["eligibleDeclarations"], 0)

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


    def test_source_backed_private_discovery_is_advisory(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "PrivateFixture.lean").write_text("""import Lean
structure R where
  value : Nat
  next : Nat → Nat
private def left (n : Nat) := Nat.add (Nat.succ n) 17
private def right (n : Nat) := Nat.add (Nat.succ n) 23
private def identicalLeft (n : Nat) := Nat.mul n 9
private def identicalRight (n : Nat) := Nat.mul n 9
""", encoding="utf-8")
            env = dict(os.environ, LEAN_PATH=str(root))
            subprocess.run(["lean", "-j1", "-DwarningAsError=true", "-o", "PrivateFixture.olean",
                            "PrivateFixture.lean"], cwd=root, env=env, check=True,
                           capture_output=True, text=True)
            ordinary = discover(root, ["PrivateFixture"], propose=True, env=env)
            self.assertFalse(any(m["privateName"] for g in ordinary["groups"] for m in g["members"]))
            report = discover(root, ["PrivateFixture"], propose=True, env=env, source_backed=True)
            self.assertTrue(report["sourceBackedOnly"])
            self.assertEqual(report["eligibleDeclarations"], 4)
            self.assertEqual(report["privateEligibleDeclarations"], 4)
            groups = {g["kind"]: g for g in report["groups"]}
            self.assertEqual(set(groups), {"structural-match", "typed-application"})
            self.assertEqual(groups["structural-match"]["proposal"]["status"], "not-verified")
            proposal = groups["typed-application"]["proposal"]
            self.assertEqual(proposal["status"], "kernel-checked")
            self.assertIsNone(proposal["sourcePlan"])
            self.assertTrue(all(m["privateName"] for g in report["groups"] for m in g["members"]))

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



if __name__ == "__main__":
    unittest.main()
