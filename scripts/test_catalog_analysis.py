import sqlite3
from contextlib import closing
import tempfile
import unittest
from pathlib import Path
from lean_verification.catalog_analysis import measure_dag, profile, compare, indexed_selection
from lean_verification.declaration_store import ingest, closure, closure_many


def dag(*nodes):
    return dict(universeArity=0, root=len(nodes)-1, nodes=list(nodes))


def row(name, refs=(), value=1, display="Nat", kind="definition"):
    return dict(name=name, module="M", kind=kind, type=display, privateName=False,
                references=list(refs), typeExpr=dag(["sort", ["zero"]]),
                valueExpr=None if value is None else dag(["nat", value]))


class CatalogAnalysisTests(unittest.TestCase):
    def test_shared_dag_sizes(self):
        nodes = [["nat", 1]] + [["app", i, i] for i in range(100)]
        self.assertEqual(measure_dag(dag(*nodes)), dict(dag_nodes=101, tree_nodes=2**101-1, depth=101))
        for invalid in (dag(["app", 0, 0]), dag(["nat", 1], ["nat", 2]),
                        dag(["bad"]), dag(["nat", 1], ["app", True, 0])):
            with self.assertRaises(ValueError):
                measure_dag(invalid)

    def test_profile_and_compare(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "db.sqlite"
            old = ingest(path, ["M"], [row("A", ["B"]), row("B", ["A", "External"]),
                row("C", ["B"]), row("D"), row("Gone"), row("U", value=None, kind="axiom")],
                source_key="s", tool_key="t")
            new = ingest(path, ["M"], [row("A", ["B"]), row("B", ["A", "External"], value=2),
                row("C", ["B"]), row("D", display="Nat renamed"), row("Added"),
                row("U", value=None, kind="axiom")], source_key="s2", tool_key="t2")
            with closing(sqlite3.connect(path)) as db, db:
                p = profile(db, old)
                self.assertEqual(len(p["expressions"]), 2)
                self.assertEqual(p["missing_values"], ["U"])
                self.assertEqual(p["missing_types"], [])
                self.assertEqual(closure(db, old, "B", reverse=True), ["A", "B", "C"])
                self.assertEqual(closure_many(db, old, ["B", "Gone"], reverse=True), ["A", "B", "C", "Gone"])
                diff = compare(db, old, new)
                self.assertEqual(diff["changed"], {"B": ["value_expression"]})
                self.assertEqual(diff["presentation_only"], ["D"])
                self.assertEqual(diff["added"], ["Added"])
                self.assertEqual(diff["removed"], ["Gone"])
                self.assertEqual(diff["affected_old"], ["A", "B", "C", "Gone"])
                self.assertEqual(diff["affected_new"], ["A", "Added", "B", "C"])
                self.assertEqual(diff["incomplete_expression_observations"], ["U"])
                self.assertTrue(diff["tool_context_changed"])
                self.assertFalse(diff["qualification_evidence"])
                self.assertEqual(compare(db, old, old)["affected_old"], [])
                with self.assertRaises(ValueError):
                    profile(db, "not-a-snapshot")
            other = ingest(path, ["M", "N"], [row("A")], source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, self.assertRaises(ValueError):
                compare(db, old, other)

    def test_indexed_selection(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "db.sqlite"
            distinct = dict(row("Unique"), typeExpr=dag(["sort", ["succ", ["zero"]]]))
            legacy = row("Legacy")
            del legacy["typeExpr"], legacy["valueExpr"]
            key = ingest(path, ["M"], [row("A", ["A", "B"]), row("B"),
                distinct, row("Ignored", ["A"], value=None, kind="axiom")],
                source_key="s", tool_key="t")
            incomplete = ingest(path, ["M"], [legacy], source_key="s", tool_key="t")
            singleton = ingest(path, ["M"], [distinct], source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, db:
                selected = indexed_selection(db, key, ["M"], source_key="s", tool_key="t")
                self.assertEqual(selected, {"snapshot": key, "eligible": 3, "members": {"A": 1, "B": 1}})
                for modules, source, tool in ((["N"], "s", "t"), (["M"], "s2", "t"), (["M"], "s", "t2")):
                    with self.assertRaises(ValueError):
                        indexed_selection(db, key, modules, source_key=source, tool_key=tool)
                with self.assertRaises(ValueError):
                    indexed_selection(db, incomplete, ["M"], source_key="s", tool_key="t")
                empty = indexed_selection(db, singleton, ["M"], source_key="s", tool_key="t")
                self.assertEqual(empty, {"snapshot": singleton, "eligible": 1, "members": {}})

    def test_legacy_is_not_complete(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "db.sqlite"
            legacy = row("A")
            del legacy["typeExpr"], legacy["valueExpr"]
            old = ingest(path, ["M"], [legacy], source_key="s", tool_key="t")
            new = ingest(path, ["M"], [row("A")], source_key="s", tool_key="t")
            with closing(sqlite3.connect(path)) as db, db:
                self.assertEqual(profile(db, old)["missing_types"], ["A"])
                diff = compare(db, old, new)
                self.assertEqual(diff["changed"], {"A": ["type_expression_coverage", "value_expression_coverage"]})
                self.assertEqual(diff["incomplete_expression_observations"], ["A"])
                self.assertEqual(diff["affected_new"], ["A"])


if __name__ == "__main__":
    unittest.main()
