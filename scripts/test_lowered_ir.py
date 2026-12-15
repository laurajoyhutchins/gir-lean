"""Transitive IR observations; no claim of executable equivalence."""
from copy import deepcopy
import unittest

from lean_verification.lowered_ir import compare_index, executable_identities
from lean_verification.replay_cache import digest


def name(display):
    structural = ["anonymous"]
    for piece in display.split("."):
        structural = ["str", structural, piece]
    return {"name": structural, "display": display}


def symbol(n, calls=(), *, value=0, declaration=None, kind="function"):
    return dict(symbol=name(n), kind=kind, sha256=digest([n, value]),
                calls=[name(c) for c in calls], declaration=declaration)


def module(m, symbols):
    return {"format": "legacy-olean", "artifacts": {m + ".olean": digest(m)}, "symbols": symbols}


def fixture():
    return {"encoding": 1, "modules": {
        "A": module("A", [symbol("entry", ["aux"], declaration="entry"),
                          symbol("entry._boxed", ["entry"]), symbol("independent", declaration="independent")]),
        "B": module("B", [symbol("aux", ["cycle"]), symbol("cycle", ["aux", "foreign", "missing"]),
                          symbol("foreign", kind="extern", declaration="foreign")])}}


def records(report):
    return {(s["module"], s["symbol"]["display"]): s for s in report["symbols"]}


def changed(diff):
    return {(s["module"], s["symbol"]["display"]) for s in diff["transitive_identity_changes"]}


class LoweredIRTests(unittest.TestCase):
    def test_cycle_auxiliary_and_wrapper(self):
        a = fixture()
        b = deepcopy(a)
        b["modules"]["B"]["symbols"][0]["sha256"] = digest("edit")
        report = executable_identities(a)
        r = records(report)
        self.assertEqual(r["B", "aux"]["component"], r["B", "cycle"]["component"])
        self.assertNotEqual(r["B", "aux"]["identity"], r["B", "cycle"]["identity"])
        self.assertEqual(r["A", "entry._boxed"]["coverage_gaps"],
                         ["unbound_foreign_implementation", "unobserved_ir_target"])
        self.assertEqual(r["A", "independent"]["coverage_gaps"], [])
        diff = compare_index(a, b)
        self.assertEqual(changed(diff), {("A", "entry"), ("A", "entry._boxed"), ("B", "aux"), ("B", "cycle")})
        self.assertEqual(diff["affected_linked_declarations_new"], ["entry"])
        self.assertEqual(diff["affected_linked_declarations_old"], ["entry"])
        self.assertEqual(len(diff["changed"]), 1)
        self.assertFalse(report["qualification_evidence"])
        self.assertIn("dynamic_application_targets", report["unobserved_semantics"])
        reordered = deepcopy(a)
        reordered["modules"] = dict(reversed(list(reordered["modules"].items())))
        for m in reordered["modules"].values():
            m["symbols"].reverse()
            for s in m["symbols"]:
                s["calls"].reverse()
        self.assertEqual(executable_identities(a), executable_identities(reordered))

    def test_provider_changes_and_ambiguity(self):
        a = fixture()
        b = deepcopy(a)
        b["modules"]["B"]["symbols"].append(symbol("missing"))
        self.assertIn(("A", "entry"), changed(compare_index(a, b)))
        self.assertEqual(records(executable_identities(b))["A", "entry"]["coverage_gaps"],
                         ["unbound_foreign_implementation"])
        c = deepcopy(b)
        c["modules"]["A"]["symbols"].append(symbol("aux"))
        report = executable_identities(c)
        boundary = next(r for r in report["boundary"] if r["reason"] == "ambiguous_ir_target")
        self.assertEqual(len(boundary["candidates"]), 2)
        self.assertIn("ambiguous_ir_target", records(report)["A", "entry"]["coverage_gaps"])
        d = deepcopy(c)
        d["modules"]["A"]["symbols"][-1]["sha256"] = digest("other provider")
        self.assertIn(("A", "entry"), changed(compare_index(c, d)))

    def test_context_artifact_and_links(self):
        a = fixture()
        ctx = {"tool_key": "tool", "external_context": "external"}
        other = dict(ctx, external_context="changed")
        diff = compare_index(a, a, before_context=ctx, after_context=other)
        self.assertEqual(changed(diff), set(records(executable_identities(a))) - {("A", "independent")})
        diff = compare_index(a, a, before_context=ctx, after_context=dict(ctx, tool_key="changed"))
        self.assertEqual(changed(diff), set(records(executable_identities(a))))
        b = deepcopy(a)
        b["modules"]["B"]["artifacts"]["B.olean"] = digest("artifact")
        diff = compare_index(a, b)
        self.assertEqual(diff["changed_artifact_modules"], ["B"])
        self.assertEqual(changed(diff), set())
        b["modules"]["A"]["symbols"][0]["declaration"] = None
        diff = compare_index(a, b)
        self.assertEqual(diff["affected_linked_declarations_old"], ["entry"])
        self.assertEqual(diff["affected_linked_declarations_new"], [])
        self.assertFalse(executable_identities(None)["available"])
        self.assertFalse(compare_index(a, None)["available"])


if __name__ == "__main__":
    unittest.main()
