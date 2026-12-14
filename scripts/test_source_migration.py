"""Exercise the shared transaction independently of any project compiler."""
import json
from pathlib import Path
import unittest

from lean_verification.resources import lean_command
from lean_verification.source_migration import (
    HELPER_MARKER, HELPER_PREFIX, locate_rows, propose_module, source_tools, trial,
)

MARKER = "RANGE "


def rows(*entries):
    return "\n".join(MARKER + json.dumps(row) for row in entries)


class SourceMigration(unittest.TestCase):
    def test_range_validation(self):
        a = {"name": "A", "start": 0, "stop": 3}
        b = {"name": "B", "start": 2, "stop": 4}
        for log, names in ((rows(a, a), ["A"]), (rows(a, b), ["A", "B"]),
                           (rows(a), ["A", "B"]),
                           (rows({**a, "start": True}), ["A"]),
                           (rows({**a, "stop": 5}), ["A"])):
            with self.subTest(log=log, names=names), self.assertRaises(ValueError):
                locate_rows(log, names, 4, MARKER)

    def test_independent_policy_and_rollback(self):
        source = "α\na := oldA\nb := oldB\nc := oldC\n".encode()
        names = ["A", "B", "C"]
        log = rows(*({"name": n, "start": source.index(("old" + n).encode()),
                      "stop": source.index(("old" + n).encode()) + 4} for n in names))
        calls = []
        statuses = {}

        def run(data):
            calls.append(data)
            if b"#locate" in data:
                return True, log
            if b"rejectB" in data and b"checked[rejectB]" not in data:
                return False, "clean variant failed"
            return True, ""

        replacements = {"A": b"aMuchLongerA", "B": b"rejectB", "C": b"newC"}
        options = dict(locate=lambda n: "#locate " + n, marker=MARKER,
                       replacement=lambda row: replacements[row["name"]],
                       checked=lambda new, old: b"checked[" + new + b"][" + old + b"]")
        proposed = propose_module(source, names, run,
                                  lambda n, s, _: statuses.update({n: s}), **options)
        self.assertEqual(statuses, {"C": "proposed", "B": "rejected", "A": "proposed"})
        self.assertEqual(proposed, source.replace(b"oldC", b"newC").replace(b"oldA", b"aMuchLongerA"))
        self.assertNotIn(b"rejectB", calls[-2])
        self.assertIn(b"checked[newC][oldC]", calls[-2])
        self.assertIn(b"checked[aMuchLongerA][oldA]", calls[-2])
        statuses.clear()
        self.assertEqual(propose_module(source, names, run,
                                       lambda n, s, _: statuses.update({n: s}),
                                       prefer=lambda old, new: len(new) < len(old), **options), source)
        self.assertEqual(set(statuses.values()), {"skipped"})


    def test_generic_lean_helper(self):
        source = ("import Lean.Elab.Tactic\nnamespace Plain\n-- Unicode λ, α\n"
                  "def original (x : Nat) : Nat := x + 0\n"
                  "def different (x : Nat) : Nat := x + 1\nend Plain\n").encode("utf-8")
        outcomes = {}
        root = Path(__file__).resolve().parents[1]
        command = lean_command()
        with source_tools(command, root) as env:
            proposed = propose_module(
                source, ["Plain.original", "Plain.different"],
                lambda data: trial(command, root, "Trial.Plain", (), data, None, env=env),
                lambda n, status, detail: outcomes.update({n: (status, detail)}),
                locate=lambda n: "#locate_declaration_body " + n,
                marker=HELPER_MARKER,
                replacement=lambda row: b"x",
                checked=lambda new, old: b"verified_replacement% (" + new + b") (" + old + b")",
                instrumented_prefix=HELPER_PREFIX)
        self.assertEqual({n: s for n, (s, _) in outcomes.items()},
                         {"Plain.original": "proposed", "Plain.different": "rejected"}, outcomes)
        self.assertEqual(proposed, source.replace(b"x + 0", b"x"))
        self.assertNotIn(HELPER_PREFIX, proposed)
        self.assertNotIn(b"verified_replacement%", proposed)


if __name__ == "__main__":
    unittest.main()
