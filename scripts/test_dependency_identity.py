import random
import sqlite3
from contextlib import closing
import unittest
import tempfile
from pathlib import Path
from lean_verification.catalog_analysis import dependency_identities, compare
from lean_verification.declaration_store import ingest
from lean_verification.graph import dependency_components, reachable


class DependencyIdentityTests(unittest.TestCase):
    def test_components_against_reachability(self):
        rng = random.Random(42)
        for size in range(1, 25):
            graph = {str(n): {str(d) for d in range(size) if rng.random() < .15}
                     for n in range(size)}
            components = dependency_components(graph)
            owner = {n: i for i, g in enumerate(components) for n in g}
            self.assertEqual(set(owner), set(graph))
            reach = {n: reachable(graph, [n]) for n in graph}
            for n in graph:
                for d in graph:
                    self.assertEqual(owner[n] == owner[d], d in reach[n] and n in reach[d])
                self.assertTrue(all(owner[d] <= owner[n] for d in graph[n]))
            self.assertEqual(components, dependency_components(dict(reversed(list(graph.items())))))
        with self.assertRaises(ValueError):
            dependency_components({"x": {"missing"}})

    def test_deep_graph(self):
        graph = {str(i): {str(i-1)} if i else set() for i in range(5000)}
        groups = dependency_components(graph)
        self.assertEqual(groups, [(str(i),) for i in range(5000)])

    def test_observed_identity_and_coverage(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "catalog.sqlite"
            keys = {}
            def dag(tag, value):
                return {"universeArity": 0, "root": 0, "nodes": [[tag, value]]}
            def put(key, value="v1", tool="t", external="Ext", display="Nat", legacy=False):
                edges = {"A": ["B"], "B": ["A", external], "C": ["A"], "User": ["Legacy"]}
                rows = []
                for n, kind in (("A", "definition"), ("B", "definition"), ("C", "theorem"),
                                ("Independent", "definition"), ("Legacy", "definition"), ("User", "definition")):
                    row = dict(name=n, module="M", kind=kind, privateName=False,
                               type=display, references=edges.get(n, []))
                    if n != "Legacy" or not legacy:
                        row.update(typeExpr=dag("sort", ["zero"]),
                                   valueExpr=dag("string", value if n == "B" else "v0"))
                    rows.append(row)
                keys[key] = ingest(path, ["M"], rows, source_key=key, tool_key=tool)
            put("old", legacy=True)
            put("new", value="v2", legacy=True)
            put("display", display="Other rendering", legacy=True)
            put("external", external="Other", legacy=True)
            put("tool", tool="new tool", legacy=True)
            put("complete")
            with closing(sqlite3.connect(path)) as db, db:
                reports = {k: dependency_identities(db, v) for k, v in keys.items()}
                self.assertEqual(reports["old"], dependency_identities(db, keys["old"]))
                self.assertEqual(compare(db, keys["old"], keys["new"])["observed_dependency_identity_changes"], ["A", "B", "C"])
                self.assertEqual(db.execute("PRAGMA foreign_key_check").fetchall(), [])
            a = reports["old"]["declarations"]
            def changed(k):
                return {n for n,r in reports[k]["declarations"].items() if r["identity"] != a[n]["identity"]}
            self.assertEqual(changed("new"), {"A","B","C"})
            self.assertEqual(changed("external"), {"A","B","C"})
            self.assertEqual(changed("display"), {"Legacy","User"})
            self.assertEqual(changed("tool"), set(a))
            self.assertEqual(changed("complete"), {"Legacy","User"})
            self.assertEqual(a["A"]["component"], a["B"]["component"])
            self.assertNotEqual(a["A"]["identity"], a["B"]["identity"])
            self.assertEqual(a["C"]["coverage_gaps"], ["missing_compiler_metadata", "missing_kernel_metadata", "unobserved_external"])
            self.assertEqual(a["User"]["coverage_gaps"], ["missing_compiler_metadata", "missing_kernel_metadata", "missing_type","missing_value"])
            self.assertEqual(a["Independent"]["coverage_gaps"], ["missing_compiler_metadata", "missing_kernel_metadata"])
            self.assertFalse(reports["old"]["qualification_evidence"])
            self.assertTrue(reports["old"]["unobserved_metadata"])


if __name__ == "__main__":
    unittest.main()
