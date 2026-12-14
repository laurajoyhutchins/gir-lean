"""Regression for the parameterized v0.16 structural objective."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from lean_verification.structural_normalized import (
    counts, load_names, measure, rank, size_rank,
)

class StructuralNormalized(unittest.TestCase):
    def test_project_vocabulary(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "environment.json"
            p.write_text(json.dumps(["And.left", "Nat.succ"]))
            known = load_names(p, hashlib.sha256(p.read_bytes()).hexdigest())
            with self.assertRaises(ValueError):
                load_names(p, "wrong")
        h = ["ident", "h"]
        variants = [
            ["node", "Lean.Parser.Term.app", [["ident", "And.left"], ["node", "null", [h]]]],
            ["ident", "h.left"],
            ["node", "Lean.Parser.Term.proj", [h, ["atom", "."], ["node", "fieldIdx", [["atom", "1"]]]]],
        ]
        self.assertEqual([counts([x], known)["tokens"] for x in variants], [2, 2, 2])
        ast = {"imports": ["Example"], "errors": False, "commands": variants}
        self.assertEqual(size_rank(measure(ast, known, ["Example"])), (6, 6))
        with self.assertRaises(ValueError):
            measure(ast, known, ["Other"])
        with self.assertRaises(ValueError):
            measure(dict(ast, errors=True), known, ["Example"])

    def test_lexicographic(self):
        self.assertLess(rank(dict(tokens=781, parser_tokens=999, raw_heartbeats=10**20)), (782, 729, 1))
        self.assertLess(rank(dict(tokens=782, parser_tokens=729, raw_heartbeats=10**20)), (782, 765, 1))
        self.assertLess(rank(dict(tokens=782, parser_tokens=729, raw_heartbeats=99)), (782, 729, 100))
        with self.assertRaises(ValueError):
            rank(dict(tokens=782, parser_tokens=729, raw_heartbeats=-1))

if __name__ == "__main__":
    unittest.main()
