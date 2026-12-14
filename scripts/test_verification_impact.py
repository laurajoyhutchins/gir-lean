"""Regression tests for the informational module change cone."""
import unittest
from verification_impact import impact


class ImpactTests(unittest.TestCase):
    graph = {'A': [], 'B': ['A'], 'C': ['A'], 'D': ['B', 'C'], 'E': []}

    def test_shared_dependency(self):
        self.assertEqual(set(impact(self.graph, {'A'})), {'A', 'B', 'C', 'D'})
        self.assertEqual(impact(self.graph, {'A'})['D'], 'depends on B, C')

    def test_one_branch(self):
        self.assertEqual(set(impact(self.graph, {'B'})), {'B', 'D'})

    def test_no_change(self):
        self.assertEqual(impact(self.graph, set()), {})

    def test_context_change(self):
        self.assertEqual(set(impact(self.graph, set(), True)), set(self.graph))

    def test_unrelated(self):
        self.assertEqual(impact(self.graph, {'E'}), {'E': 'source changed'})

    def test_missing_dependency(self):
        with self.assertRaises(ValueError):
            impact({'A': ['missing']}, {'A'})


if __name__ == '__main__':
    unittest.main()
