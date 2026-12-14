import GIR.Algebra.DensePairUpdate
import GIR.Algebra.BoundedCoefficients
import GIRSignedFold
import ToTuring.Lib.List3
import ToTuring.Lib.Unary

/-! Compile the actual dense pair update by the recovered PolyT
closure library. The destination is already supplied at this boundary;
numeric target generation and the outer traversal are not certified
by this theorem. No register or stack placement is specified here. -/
namespace GIR.Complexity.PolyTDensePair
open Groundwork GIR.Algebra.DensePairUpdate
set_option maxHeartbeats 600000

abbrev Input := Option Nat × Int × Int × List Int

theorem update_poly :
    PolyT (fun p : Input => applyPair p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hlist : PolyT (fun p : Input => p.2.2.2) := by fun_prop
  have hr : PolyT (fun p : Input => List.range p.2.2.2.length) :=
    PolyT.range (Unary.of_length hlist)
  have hbody : PolyT (fun q : Input × Nat =>
    if q.1.1 = some q.2 then
      q.1.2.2.2.getD q.2 0 + q.1.2.1*q.1.2.2.1
    else q.1.2.2.2.getD q.2 0) := by
    apply PolyT.ite'
    · exact PolyT.decide_eq (PolyT.fst (PolyT.fst PolyT.id'))
        (PolyT.comp (f := some) (by fun_prop) (PolyT.snd PolyT.id'))
    · fun_prop
    · fun_prop
  exact (PolyT.map hbody hr).congr fun p =>
    (applyPair_eq_map p.1 p.2.1 p.2.2.1 p.2.2.2).symm

/-- The right coefficient lookup belongs to the same operation, rather
than an uncharged host callback. The caller retains its left coefficient
throughout the row. -/
abbrev RowInput := Option Nat × Int × Nat × List Int × List Int

theorem row_update_poly : PolyT (fun p : RowInput =>
    applyPair p.1 p.2.1 (p.2.2.2.1.getD p.2.2.1 0) p.2.2.2.2) := by
  exact PolyT.comp
    (g := fun p : RowInput => (p.1,p.2.1,p.2.2.2.1.getD p.2.2.1 0,p.2.2.2.2))
    update_poly (by fun_prop)

open GIR.Algebra.OwnershipQuotient

/-- The existing mixed-radix target at the least significant digit.
An overweight current coordinate discards the contribution. -/
theorem cellProduct_zero (c i j : Nat) :
    cellProduct c 0 i j = if i+j ≤ c then some (i+j) else none := by
  by_cases h : i+j ≤ c <;> simp [cellProduct, decode, combine, project, index, h]

/-- Numeric recurrence for the existing target, not a new ownership
rule. Earlier coordinates saturate; only the current digit truncates. -/
theorem cellProduct_succ (c a i j : Nat) :
    cellProduct c (a+1) i j =
      (cellProduct c a (i % cells c a) (j % cells c a)).map
        (fun k => min (c+1) (i / cells c a + j / cells c a) * cells c a + k) := by
  unfold cellProduct
  simp only [decode, combine, List.zipWith_cons_cons, project]
  cases project c a
      (List.zipWith (·+·) (decode c a (i % cells c a)) (decode c a (j % cells c a))) <;>
    simp [index]

/-- The radix weight is binary output, computed with the imported
power theorem. Only the axis count needs a unary bound; the cap does not. -/
theorem cells_poly {α : Type} [Enc α] {c a : α → Nat}
    (hc : PolyT c) (ha : Unary a) :
    PolyT (fun x => cells (c x) (a x)) := by
  have hb : PolyT (fun x => c x+2) := by fun_prop
  have hp := PolyT.pow_unary hb ha
  have ht : PolyT (fun x => (c x+1)*(c x+2)^(a x)) :=
    PolyT.mul (by fun_prop) hp
  exact ht.congr fun x => (cells_formula (c x) (a x)).symm

/-- All arithmetic in a successor digit is compiler-supplied. The
radix weight and recursively obtained suffix index are explicit typed
values, not a host target oracle. -/
theorem target_digit_poly :
    PolyT (fun p : Nat × Nat × Nat × Nat × Nat =>
      min (p.1+1) (p.2.2.1 / p.2.1 + p.2.2.2.1 / p.2.1) * p.2.1 + p.2.2.2.2) := by
  let T := Nat × Nat × Nat × Nat × Nat
  have hc : PolyT (fun p : T => p.1+1) := PolyT.add PolyT.id'.fst (PolyT.const 1)
  have hi : PolyT (fun p : T => p.2.2.1 / p.2.1) := PolyT.div PolyT.id'.snd.snd.fst PolyT.id'.snd.fst
  have hj : PolyT (fun p : T => p.2.2.2.1 / p.2.1) := PolyT.div PolyT.id'.snd.snd.snd.fst PolyT.id'.snd.fst
  have hw : PolyT (fun p : T => p.2.1) := PolyT.id'.snd.fst
  have hk : PolyT (fun p : T => p.2.2.2.2) := PolyT.id'.snd.snd.snd.snd
  exact PolyT.add (PolyT.mul (PolyT.min' hc (PolyT.add hi hj)) hw) hk

theorem target_remainder_poly :
    PolyT (fun p : Nat × Nat × Nat =>
      (p.2.1 % p.1, p.2.2 % p.1)) := by
  fun_prop

/-- The compiler visits one weight per earlier axis, not one per possible
target index. The order is the one in the existing cellProduct recurrence. -/
def radixWeights (c : Nat) : Nat → List Nat
  | 0 => []
  | a+1 => cells c a :: radixWeights c a

abbrev DigitState := (Nat × Nat) × Nat

def digitStep (c : Nat) (s : DigitState) (w : Nat) : DigitState :=
  ((s.1.1 % w, s.1.2 % w),
    min (c+1) (s.1.1 / w + s.1.2 / w) * w + s.2)

def digitFinish (c : Nat) (s : DigitState) : Option Nat :=
  if s.1.1+s.1.2 ≤ c then some (s.2+(s.1.1+s.1.2)) else none

/-- Each fold prefix carries just two remaining indices and the sum of
the processed high digits. The last low digit alone tests truncation. -/
theorem digitFold_value (c a i j k : Nat) :
    digitFinish c ((radixWeights c a).foldl (digitStep c) ((i,j),k)) =
      (cellProduct c a i j).map (fun t => k+t) := by
  induction a generalizing i j k with
  | zero =>
    rw [cellProduct_zero]
    by_cases h : i+j ≤ c <;> simp [radixWeights, digitFinish, h]
  | succ a ih =>
    rw [radixWeights, List.foldl_cons]
    change digitFinish c ((radixWeights c a).foldl (digitStep c)
      ((i % cells c a,j % cells c a),
        min (c+1) (i / cells c a + j / cells c a) * cells c a+k)) = _
    rw [ih, cellProduct_succ]
    cases h : cellProduct c a (i % cells c a) (j % cells c a) <;>
      simp [Nat.add_left_comm, Nat.add_comm]

/-- Reuse the previously certified binary arithmetic, including both
remainders. The compiler chooses the encoding and physical placement. -/
theorem digitStep_poly :
    PolyT (fun p : Nat × DigitState × Nat => digitStep p.1 p.2.1 p.2.2) := by
  have hr := PolyT.comp
    (g := fun p : Nat × DigitState × Nat =>
      (p.2.2,p.2.1.1.1,p.2.1.1.2))
    target_remainder_poly (by fun_prop)
  have hk := PolyT.comp
    (g := fun p : Nat × DigitState × Nat =>
      (p.1,p.2.2,p.2.1.1.1,p.2.1.1.2,p.2.1.2))
    target_digit_poly (by fun_prop)
  exact PolyT.prodMk hr hk

/-- The two remaining indices cannot increase. Each step increases the
binary accumulator length by at most one digit and its weight, plus
constant framing. No bound proportional to the numeric index is used. -/
theorem digitStep_len (c : Nat) (s : DigitState) (w : Nat) :
    len (digitStep c s w) ≤ len s + len c + len w + len (1 : Nat) + 8 := by
  let d := min (c+1) (s.1.1 / w + s.1.2 / w)
  have hi := len_nat_mono (Nat.mod_le s.1.1 w)
  have hj := len_nat_mono (Nat.mod_le s.1.2 w)
  have hd : len d ≤ len (c+1) := len_nat_mono (Nat.min_le_left _ _)
  have hc : len (c+1) ≤ len c + len (1 : Nat) + 4 :=
    (len_nat_mono (show c+1 ≤ c+c+1 by omega)).trans (PolyT.len_dbl_add_le c 1)
  have hm := PolyT.len_mul_le d w
  have hk : len (d*w+s.2) ≤ len s.2 + len (d*w) + 4 := by
    rw [Nat.add_comm]
    exact (len_nat_mono (show s.2+d*w ≤ s.2+s.2+d*w by omega)).trans
      (PolyT.len_dbl_add_le s.2 (d*w))
  change len ((s.1.1 % w,s.1.2 % w),d*w+s.2) ≤ _
  rw [len_pair, len_pair]
  have hs : len s = len s.1.1 + len s.1.2 + 2 + len s.2 + 2 := by
    rw [← len_pair s.1.1 s.1.2, ← len_pair s.1 s.2]
  omega

abbrev TargetInput := Nat × Nat × Nat × List Nat

/-- The actual fold is polynomial in the encoded cap, indices and
explicit weight list; generation of that list is certified separately. -/
theorem digitFold_poly :
    PolyT (fun p : TargetInput =>
      p.2.2.2.foldl (digitStep p.1) ((p.2.1,p.2.2.1),0)) := by
  refine PolyT.foldl_add
    (g := fun (p : TargetInput) (s : DigitState) w => digitStep p.1 s w)
    (by fun_prop) (by fun_prop) ?_
    ⟨fun n => 2*n+(len (1 : Nat)+8),
      ((PB.const 2).mul PB.id').add (PB.const _), ?_⟩
  · exact PolyT.comp
      (g := fun p : TargetInput × DigitState × Nat => (p.1.1,p.2.1,p.2.2))
      digitStep_poly (by fun_prop)
  · intro p s w hw
    have hm := len_le_of_mem hw
    have hs := digitStep_len p.1 s w
    change len (digitStep p.1 s w) ≤ len s + (2*len p+(len (1 : Nat)+8))
    rcases p with ⟨c,i,j,ws⟩
    simp only [len_pair] at *
    omega

theorem digitFinish_poly :
    PolyT (fun p : Nat × DigitState => digitFinish p.1 p.2) := by
  unfold digitFinish
  fun_prop

theorem targetFold_poly :
    PolyT (fun p : TargetInput =>
      digitFinish p.1 (p.2.2.2.foldl (digitStep p.1) ((p.2.1,p.2.2.1),0))) := by
  exact PolyT.comp digitFinish_poly (PolyT.prodMk (by fun_prop) digitFold_poly)

theorem radixWeights_range (c a : Nat) :
    radixWeights c a = ((List.range a).reverse).map (cells c) := by
  induction a with
  | zero => rfl
  | succ a ih => simp [radixWeights, List.range_succ, ih]

set_option maxHeartbeats 2000000 in
/-- Weight generation itself is part of the certified computation.
Clamping the map argument to a unary-bounded axis count makes the power
certificate total on every encoded callback input, not just visited ones. -/
theorem radixWeights_poly {α : Type} [Enc α] {c a : α → Nat}
    (hc : PolyT c) (ha : Unary a) :
    PolyT (fun x => radixWeights (c x) (a x)) := by
  have hr : PolyT (fun x : α => (List.range (a x)).reverse) := PolyT.reverse (PolyT.range ha)
  have hau : Unary (fun p : α × Nat => a p.1) := ha.comp (PolyT.id'.fst : PolyT (fun p : α × Nat => p.1))
  have hap : PolyT (fun p : α × Nat => a p.1) := hau.poly
  have hmin : PolyT (fun p : α × Nat => min p.2 (a p.1)) := PolyT.min' PolyT.id'.snd hap
  have hk : Unary (fun p : α × Nat => min p.2 (a p.1)) :=
    Unary.of_le hau hmin (fun p => Nat.min_le_right _ _)
  have hb : PolyT (fun p : α × Nat => c p.1) := PolyT.comp hc PolyT.id'.fst
  have hmap : PolyT (fun p : α × Nat => cells (c p.1) (min p.2 (a p.1))) := cells_poly hb hk
  have hm : PolyT (fun x : α => ((List.range (a x)).reverse).map (fun j => cells (c x) (min j (a x)))) :=
    PolyT.map (f:=fun x j => cells (c x) (min j (a x))) hmap hr
  refine hm.congr fun x => ?_
  rw [radixWeights_range]
  apply List.map_congr_left
  intro k hk'
  have hmem : k ∈ List.range (a x) := by simpa using hk'
  rw [Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hmem))]

/-- Full target certificate with one explicit unary axis hypothesis.
There is no precomputed target, supplied arithmetic oracle, or per-cell
machine implementation at this boundary. -/
theorem cellProduct_poly {α : Type} [Enc α] {c a i j : α → Nat}
    (hc : PolyT c) (ha : Unary a) (hi : PolyT i) (hj : PolyT j) :
    PolyT (fun x => cellProduct (c x) (a x) (i x) (j x)) := by
  have hw := radixWeights_poly hc ha
  have hinput := PolyT.prodMk hc (PolyT.prodMk hi (PolyT.prodMk hj hw))
  refine (PolyT.comp targetFold_poly hinput).congr fun x => ?_
  rw [digitFold_value]
  cases cellProduct (c x) (a x) (i x) (j x) <;> simp

example : cellProduct 2 1 9 1 = some 10 := by decide
example : cellProduct 2 1 10 2 = none := by decide

#print axioms update_poly
#print axioms row_update_poly
#print axioms cellProduct_zero
#print axioms cellProduct_succ
#print axioms cells_poly
#print axioms target_digit_poly
#print axioms target_remainder_poly
#print axioms digitFold_value
#print axioms digitStep_poly
#print axioms digitStep_len
#print axioms digitFold_poly
#print axioms digitFinish_poly
#print axioms targetFold_poly
#print axioms radixWeights_range
#print axioms radixWeights_poly
#print axioms cellProduct_poly
end GIR.Complexity.PolyTDensePair
