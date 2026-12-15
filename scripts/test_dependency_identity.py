import random
import sqlite3
import unittest
from lean_verification.catalog_analysis import dependency_identities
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
        with sqlite3.connect(":memory:") as db:
            db.executescript("""
                CREATE TABLE snapshot(id,source_key,tool_key);
                CREATE TABLE module(snapshot,name);
                CREATE TABLE declaration(snapshot,name,module,kind,private,type);
                CREATE VIEW local_declaration AS SELECT * FROM declaration WHERE module IS NOT NULL;
                CREATE VIEW external_boundary AS SELECT * FROM declaration WHERE module IS NULL;
                CREATE TABLE declaration_expression(snapshot,name,role,expression);
                CREATE TABLE reference(snapshot,source,target);
            """)
            def put(key, value="v1", tool="t", external="Ext", display="Nat", legacy=False):
                db.execute("INSERT INTO snapshot VALUES (?,?,?)", (key, key, tool))
                db.execute("INSERT INTO module VALUES (?,?)", (key,"M"))
                for n, kind in (("A","definition"), ("B","definition"), ("C","theorem"),
                                ("Independent","definition"), ("Legacy","definition"), ("User","definition")):
                    db.execute("INSERT INTO declaration VALUES (?,?,?,?,?,?)", (key,n,"M",kind,0,display))
                    if n == "Legacy" and legacy:
                        continue
                    for role, expr in (("type","t1"), ("value", value if n == "B" else "v0")):
                        db.execute("INSERT INTO declaration_expression VALUES (?,?,?,?)", (key,n,role,expr))
                db.execute("INSERT INTO declaration VALUES (?,?,NULL,NULL,NULL,NULL)", (key,external))
                db.executemany("INSERT INTO reference VALUES (?,?,?)", [(key,a,b) for a,b in
                    [("A","B"),("B","A"),("B",external),("C","A"),("User","Legacy")]])
            put("old", legacy=True)
            put("new", value="v2", legacy=True)
            put("display", display="Other rendering", legacy=True)
            put("external", external="Other", legacy=True)
            put("tool", tool="new tool", legacy=True)
            put("complete")
            reports = {k: dependency_identities(db,k) for k in ["old","new","display","external","tool","complete"]}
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
            self.assertEqual(a["C"]["coverage_gaps"], ["unobserved_external"])
            self.assertEqual(a["User"]["coverage_gaps"], ["missing_type","missing_value"])
            self.assertEqual(a["Independent"]["coverage_gaps"], [])
            self.assertFalse(reports["old"]["qualification_evidence"])
            self.assertTrue(reports["old"]["unobserved_metadata"])
            self.assertEqual(reports["old"], dependency_identities(db,"old"))


if __name__ == "__main__":
    unittest.main()
