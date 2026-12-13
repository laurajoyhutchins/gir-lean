import GIR.Complexity.Polynomial.PolyTDensePair
import GIR.Complexity.Composition.NumberedWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTDensePair
open Groundwork GIR.Algebra.DensePairUpdate
open GIR.Algebra.OwnershipQuotient
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def update_numbered :
    NumberedPolyTWitness (fun p : Input => applyPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let hlist : NumberedPolyTWitness (fun p : Input => p.2.2.2) := by numbered_fun
  let hr : NumberedPolyTWitness (fun p : Input => List.range p.2.2.2.length) :=
    NumberedPolyTWitness.range (NumberedPolyTWitness.unary_of_length hlist)
  let hbody : NumberedPolyTWitness (fun q : Input × Nat =>
    if q.1.1 = some q.2 then
      q.1.2.2.2.getD q.2 0 + q.1.2.1*q.1.2.2.1
    else q.1.2.2.2.getD q.2 0) := by
    numbered_fun
  exact (NumberedPolyTWitness.map hbody hr).congr fun p =>
    (applyPair_eq_map p.1 p.2.1 p.2.2.1 p.2.2.2).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def row_update_numbered : NumberedPolyTWitness (fun p : RowInput =>
    applyPair p.1 p.2.1 (p.2.2.2.1.getD p.2.2.1 0) p.2.2.2.2) := by
  exact NumberedPolyTWitness.comp
    (g := fun p : RowInput => (p.1,p.2.1,p.2.2.2.1.getD p.2.2.1 0,p.2.2.2.2))
    update_numbered (by numbered_fun)

open GIR.Algebra.OwnershipQuotient

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cells_numbered {α : Type} [Enc α] {c a : α → Nat}
    (hc : NumberedPolyTWitness c) (ha : UnaryWitness a) :
    NumberedPolyTWitness (fun x => cells (c x) (a x)) := by
  let hb : NumberedPolyTWitness (fun x => c x+2) := by numbered_fun
  let hp := NumberedPolyTWitness.pow_unary hb ha
  let ht : NumberedPolyTWitness (fun x => (c x+1)*(c x+2)^(a x)) :=
    NumberedPolyTWitness.mul (by numbered_fun) hp
  exact ht.congr fun x => (cells_formula (c x) (a x)).symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def target_digit_numbered :
    NumberedPolyTWitness (fun p : Nat × Nat × Nat × Nat × Nat =>
      min (p.1+1) (p.2.2.1 / p.2.1 + p.2.2.2.1 / p.2.1) * p.2.1 + p.2.2.2.2) := by
  let T := Nat × Nat × Nat × Nat × Nat
  let hc : NumberedPolyTWitness (fun p : T => p.1+1) := NumberedPolyTWitness.add NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.const 1)
  let hi : NumberedPolyTWitness (fun p : T => p.2.2.1 / p.2.1) := NumberedPolyTWitness.div NumberedPolyTWitness.id'.snd.snd.fst NumberedPolyTWitness.id'.snd.fst
  let hj : NumberedPolyTWitness (fun p : T => p.2.2.2.1 / p.2.1) := NumberedPolyTWitness.div NumberedPolyTWitness.id'.snd.snd.snd.fst NumberedPolyTWitness.id'.snd.fst
  let hw : NumberedPolyTWitness (fun p : T => p.2.1) := NumberedPolyTWitness.id'.snd.fst
  let hk : NumberedPolyTWitness (fun p : T => p.2.2.2.2) := NumberedPolyTWitness.id'.snd.snd.snd.snd
  exact NumberedPolyTWitness.add (NumberedPolyTWitness.mul (NumberedPolyTWitness.min' hc (NumberedPolyTWitness.add hi hj)) hw) hk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def target_remainder_numbered :
    NumberedPolyTWitness (fun p : Nat × Nat × Nat =>
      (p.2.1 % p.1, p.2.2 % p.1)) := by
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def digitStep_numbered :
    NumberedPolyTWitness (fun p : Nat × DigitState × Nat => digitStep p.1 p.2.1 p.2.2) := by
  let hr := NumberedPolyTWitness.comp
    (g := fun p : Nat × DigitState × Nat =>
      (p.2.2,p.2.1.1.1,p.2.1.1.2))
    target_remainder_numbered (by numbered_fun)
  let hk := NumberedPolyTWitness.comp
    (g := fun p : Nat × DigitState × Nat =>
      (p.1,p.2.2,p.2.1.1.1,p.2.1.1.2,p.2.1.2))
    target_digit_numbered (by numbered_fun)
  exact NumberedPolyTWitness.prodMk hr hk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def digitFold_numbered :
    NumberedPolyTWitness (fun p : TargetInput =>
      p.2.2.2.foldl (digitStep p.1) ((p.2.1,p.2.2.1),0)) := by
  refine NumberedPolyTWitness.foldlAddBound
    (g := fun (p : TargetInput) (s : DigitState) w => digitStep p.1 s w)
    (by numbered_fun) (by numbered_fun) ?_
    ⟨fun n => 2*n+(len (1 : Nat)+8),
      ((PBWitness.const 2).mul PBWitness.id').add (PBWitness.const _), ?_⟩
  · exact NumberedPolyTWitness.comp
      (g := fun p : TargetInput × DigitState × Nat => (p.1.1,p.2.1,p.2.2))
      digitStep_numbered (by numbered_fun)
  · intro p s w hw
    have hm := len_le_of_mem hw
    have hs := digitStep_len p.1 s w
    change len (digitStep p.1 s w) ≤ len s + (2*len p+(len (1 : Nat)+8))
    rcases p with ⟨c,i,j,ws⟩
    simp only [len_pair] at *
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def digitFinish_numbered :
    NumberedPolyTWitness (fun p : Nat × DigitState => digitFinish p.1 p.2) := by
  unfold digitFinish
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def targetFold_numbered :
    NumberedPolyTWitness (fun p : TargetInput =>
      digitFinish p.1 (p.2.2.2.foldl (digitStep p.1) ((p.2.1,p.2.2.1),0))) := by
  exact NumberedPolyTWitness.comp digitFinish_numbered (NumberedPolyTWitness.prodMk (by numbered_fun) digitFold_numbered)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def radixWeights_numbered {α : Type} [Enc α] {c a : α → Nat}
    (hc : NumberedPolyTWitness c) (ha : UnaryWitness a) :
    NumberedPolyTWitness (fun x => radixWeights (c x) (a x)) := by
  let hr : NumberedPolyTWitness (fun x : α => (List.range (a x)).reverse) := NumberedPolyTWitness.reverse (NumberedPolyTWitness.range ha)
  let hau : UnaryWitness (fun p : α × Nat => a p.1) := ha.comp (NumberedPolyTWitness.id'.fst : NumberedPolyTWitness (fun p : α × Nat => p.1))
  let hap : NumberedPolyTWitness (fun p : α × Nat => a p.1) := hau.unary_poly
  let hmin : NumberedPolyTWitness (fun p : α × Nat => min p.2 (a p.1)) := NumberedPolyTWitness.min' NumberedPolyTWitness.id'.snd hap
  let hk : UnaryWitness (fun p : α × Nat => min p.2 (a p.1)) :=
    NumberedPolyTWitness.unary_of_le hau hmin (fun p => Nat.min_le_right _ _)
  let hb : NumberedPolyTWitness (fun p : α × Nat => c p.1) := NumberedPolyTWitness.comp hc NumberedPolyTWitness.id'.fst
  let hmap : NumberedPolyTWitness (fun p : α × Nat => cells (c p.1) (min p.2 (a p.1))) := cells_numbered hb hk
  let hm : NumberedPolyTWitness (fun x : α => ((List.range (a x)).reverse).map (fun j => cells (c x) (min j (a x)))) :=
    NumberedPolyTWitness.map (f:=fun x j => cells (c x) (min j (a x))) hmap hr
  refine hm.congr fun x => ?_
  rw [radixWeights_range]
  apply List.map_congr_left
  intro k hk'
  have hmem : k ∈ List.range (a x) := by simpa using hk'
  rw [Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hmem))]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def cellProduct_numbered {α : Type} [Enc α] {c a i j : α → Nat}
    (hc : NumberedPolyTWitness c) (ha : UnaryWitness a) (hi : NumberedPolyTWitness i) (hj : NumberedPolyTWitness j) :
    NumberedPolyTWitness (fun x => cellProduct (c x) (a x) (i x) (j x)) := by
  let hw := radixWeights_numbered hc ha
  let hinput := NumberedPolyTWitness.prodMk hc (NumberedPolyTWitness.prodMk hi (NumberedPolyTWitness.prodMk hj hw))
  refine (NumberedPolyTWitness.comp targetFold_numbered hinput).congr fun x => ?_
  rw [digitFold_value]
  cases cellProduct (c x) (a x) (i x) (j x) <;> simp

end GIR.Complexity.PolyTDensePair
