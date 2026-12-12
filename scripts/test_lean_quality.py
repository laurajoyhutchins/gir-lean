import unittest
from check_lean_quality import added_line_errors


class QualityTests(unittest.TestCase):
    def test_source(self):
        diff = ("+++ b/GIR/A.lean\n+set_option linter.all false\n"
                "+set_option maxHeartbeats 0 in\n+set_option maxRecDepth 4096\n"
                "+set_option maxHeartbeats 500000 in\n"
                "+def x := 1  \n+++ b/vendor/A.lean\n+set_option linter.all false\n")
        self.assertEqual(len(added_line_errors(diff)), 4)

if __name__ == "__main__":
    unittest.main()
