import GIR.Complexity.Polynomial.PolyTContractionTable
import GIR.Complexity.Composition.NumberedWitnessDerived
import GIR.Complexity.Composition.NumberedConvolution

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTContractionTable
open Groundwork GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Algebra.DensePairUpdate
open PolyTDensePair PolyTDenseConvolution
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def insertTarget_numbered : NumberedPolyTWitness (fun p : TargetInput => insertTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let hg : NumberedPolyTWitness (fun p : TargetInput => decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1)) := by numbered_fun
  let hw : NumberedPolyTWitness (fun p : TargetInput => (p.2.2.1.zip p.2.2.2).map fun q => min (p.1+1) q.2 * q.1) := by
    apply NumberedPolyTWitness.map (f:=fun (p : TargetInput) (q : Nat × Nat) => min (p.1+1) q.2*q.1)
    · numbered_fun
    · numbered_fun
  let hs := NumberedPolyTWitness.add (NumberedPolyTWitness.sum hw) (show NumberedPolyTWitness (fun p : TargetInput => p.2.2.2.getD p.2.1 0) by numbered_fun)
  exact (NumberedPolyTWitness.cond' hg (NumberedPolyTWitness.some' hs) (NumberedPolyTWitness.const none)).congr (fun p => by
    unfold insertTarget
    split <;> rename_i h
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = true := decide_eq_true h
      rw [hd]
      rfl
    · have hd : decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1) = false := decide_eq_false h
      rw [hd]
      rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def insert_numbered : NumberedPolyTWitness (fun p : InsertInput => insert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  unfold insert
  exact NumberedPolyTWitness.comp update_numbered (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.comp insertTarget_numbered NumberedPolyTWitness.id'.fst)
    (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 1) NumberedPolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scalar_numbered : NumberedPolyTWitness (fun p : Nat × Nat × Int × TableData => scalar p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let ht : NumberedPolyTWitness (fun p : Nat × Nat × Int × TableData => if p.1 < p.2.1 then some (0 : Nat) else none) := by numbered_fun
  exact NumberedPolyTWitness.comp update_numbered (NumberedPolyTWitness.prodMk ht (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.snd.fst (NumberedPolyTWitness.prodMk (NumberedPolyTWitness.const 1) NumberedPolyTWitness.id'.snd.snd.snd)))

end GIR.Complexity.PolyTContractionTable
