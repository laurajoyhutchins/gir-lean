import unittest
from girtools.evidence import parse, validate, report, integration_health, REQUIRED, LEGACY_REQUIRED, DEFAULT, LEGACY

SHA = "a" * 40
FULL = f"full={SHA}@123"


def row(key, deps="—", state="OPEN", evidence="pending"):
    return f"| {key} | boundary | {deps} | {state} | {evidence} |"


class ProgressTests(unittest.TestCase):
    def check(self, *lines):
        rows = parse("\n".join(lines))
        return report(rows, validate(rows))

    def test_ready_and_blocked(self):
        r = self.check(row("F01", state="ADMITTED", evidence=FULL),
                       row("P01", "F01", "QUALIFIED", FULL),
                       row("P02", "P01", "BLOCKED"),
                       row("R01", "F01"))
        self.assertEqual(r["total"], 4)
        self.assertEqual([i["id"] for i in r["admission_ready"]], ["P01"])
        self.assertEqual([i["id"] for i in r["implementation_ready"]], ["R01"])
        self.assertEqual(r["blocked"][0]["blockers"], ["P01"])
        self.assertFalse(r["done"])

    def test_integration_gate(self):
        rows = parse(row("F01", state="ADMITTED", evidence=FULL))
        self.assertFalse(report(rows, validate(rows), "BLOCKED")["done"])
        self.assertEqual(integration_health("<!-- integration: BLOCKED -->"), "BLOCKED")
        for text in ["", "<!-- integration: CLEAR --><!-- integration: BLOCKED -->"]:
            with self.assertRaises(ValueError):
                integration_health(text)

    def test_canonical_cutover_preserves_required_obligations(self):
        self.assertTrue({"F01", "F02", "U01", "P09", "R01", "U02", "L01",
                         "D01", "D02", "A01", "U03", "A02"} <= REQUIRED)
        self.assertNotIn("P07", REQUIRED)
        self.assertIn("P07", LEGACY_REQUIRED)
        active = parse(DEFAULT.read_text(encoding="utf-8"))
        historical = parse(LEGACY.read_text(encoding="utf-8"))
        validate(active, REQUIRED)
        validate(historical, LEGACY_REQUIRED)
        self.assertFalse(report(active, validate(active), "BLOCKED")["done"])

    def test_missing_required(self):
        with self.assertRaises(ValueError):
            validate(parse(row('F01')), {'F01', 'A02'})

    def test_all_admitted(self):
        self.assertTrue(self.check(row("F01", state="ADMITTED", evidence=FULL))["done"])

    def test_invalid_graphs(self):
        for lines in [
            [row("F01"), row("F01")],
            [row("F01", "F02")],
            [row("F01", "F02"), row("F02", "F01")],
            [row("F01", state="ADMITTED")],
            [row("F01", state="QUALIFIED")],
            [row("F01"), row("F02", "F01", "ADMITTED", FULL)],
            [row("F01", state="BLOCKED")],
        ]:
            with self.subTest(lines=lines), self.assertRaises(ValueError):
                self.check(*lines)


if __name__ == "__main__":
    unittest.main()
