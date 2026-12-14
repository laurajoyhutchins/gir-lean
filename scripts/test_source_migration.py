"""Exercise the shared transaction independently of any project compiler."""
import json
import unittest

from lean_verification.source_migration import locate_rows, propose_module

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


if __name__ == "__main__":
    unittest.main()
