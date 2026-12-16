"""Source-level migration integration test using the actual GIR compiler API.

Run after building GIR.Complexity.Composition.PolyTWitnessDerived.
"""
import unittest

from girtools.project import ROOT
from girtools.witness_migration import migrate_module
from lean_verification.source_migration import source_tools, trial
from lean_verification.resources import lean_command

SOURCE = """import GIR.Complexity.Composition.PolyTWitnessDerived
open Groundwork PolyTWitness
namespace WitnessMigrationTrial
-- Unicode before the ranges: λ, α, ⟨⟩.
def probe (n : Nat) : Nat := n
set_option maxHeartbeats 8000000 in
@[instance_reducible] def first : PolyTWitness probe := Groundwork.PolyTWitness.id'
def alias : PolyTWitness probe := show PolyTWitness probe from first

def probeOther (n : Nat) : Nat := n
def different : PolyTWitness probeOther :=
  Groundwork.PolyTWitness.comp Groundwork.PolyTWitness.id' Groundwork.PolyTWitness.id'

def commented : PolyTWitness probe := by
  -- This explanatory comment should survive.
  exact Groundwork.PolyTWitness.id'

def equations : Nat → PolyTWitness probe
  | _ => Groundwork.PolyTWitness.id'

def already : PolyTWitness probe := by numbered_fun
end WitnessMigrationTrial
""".encode("utf-8")


class WitnessMigration(unittest.TestCase):
    def test_source_context(self):
        outcomes = {}
        names = ["WitnessMigrationTrial." + n for n in
                 ("first", "alias", "different", "commented", "equations", "already")]
        command = lean_command(lake_env=True)
        with source_tools(command, ROOT) as env:
            updated = migrate_module(
                SOURCE, names,
                lambda data: trial(command, ROOT, "GIRTests.WitnessMigrationTrial",
                                   (), data, None, env=env),
                lambda n, status, detail: outcomes.update({n.rsplit(".", 1)[-1]: (status, detail)}))
        self.assertEqual({n: s for n, (s, _) in outcomes.items()}, {
            "first": "proposed", "alias": "proposed", "different": "rejected",
            "commented": "skipped", "equations": "skipped", "already": "skipped"}, outcomes)
        self.assertIn(b"proposed term differs from original", outcomes["different"][1].encode())
        self.assertEqual(updated.count(b"by numbered_fun"), 3)
        self.assertIn(b"-- This explanatory comment should survive.", updated)
        self.assertIn(b"def equations : Nat", updated)
        self.assertNotIn(b"verified_replacement%", updated)
        self.assertNotIn(b"import LeanVerification.SourceMigration", updated)
        self.assertLess(len(updated), len(SOURCE))


if __name__ == "__main__":
    unittest.main()
