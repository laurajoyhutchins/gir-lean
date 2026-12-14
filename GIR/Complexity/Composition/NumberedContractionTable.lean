import GIR.Complexity.Polynomial.PolyTContractionTable
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Composition.NumberedConvolution

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTContractionTable
open Groundwork GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Algebra.DensePairUpdate
open PolyTDensePair PolyTDenseConvolution
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def insertTarget_numbered : PolyTWitness (fun p : TargetInput => insertTarget p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let hg : PolyTWitness (fun p : TargetInput => decide (p.2.1 < p.2.2.2.length ∧ p.2.2.2.getD p.2.1 0 ≤ p.1)) := by numbered_fun
  let hw : PolyTWitness (fun p : TargetInput => (p.2.2.1.zip p.2.2.2).map fun q => min (p.1+1) q.2 * q.1) := by
    apply PolyTWitness.map (f:=fun (p : TargetInput) (q : Nat × Nat) => min (p.1+1) q.2*q.1)
    · numbered_fun
    · numbered_fun
  let hs := PolyTWitness.add (PolyTWitness.sum hw) (show PolyTWitness (fun p : TargetInput => p.2.2.2.getD p.2.1 0) by numbered_fun)
  exact (PolyTWitness.cond' hg (PolyTWitness.some' hs) (PolyTWitness.const none)).congr (fun p => by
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
def insert_numbered : PolyTWitness (fun p : InsertInput => insert p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2) := by
  unfold insert
  exact PolyTWitness.comp update_numbered (PolyTWitness.prodMk (PolyTWitness.comp insertTarget_numbered PolyTWitness.id'.fst)
    (PolyTWitness.prodMk PolyTWitness.id'.snd.fst (PolyTWitness.prodMk (PolyTWitness.const 1) PolyTWitness.id'.snd.snd)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scalar_numbered : PolyTWitness (fun p : Nat × Nat × Int × TableData => scalar p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let ht : PolyTWitness (fun p : Nat × Nat × Int × TableData => if p.1 < p.2.1 then some (0 : Nat) else none) := by numbered_fun
  exact PolyTWitness.comp update_numbered (PolyTWitness.prodMk ht (PolyTWitness.prodMk PolyTWitness.id'.snd.snd.fst (PolyTWitness.prodMk (PolyTWitness.const 1) PolyTWitness.id'.snd.snd.snd)))

end GIR.Complexity.PolyTContractionTable
