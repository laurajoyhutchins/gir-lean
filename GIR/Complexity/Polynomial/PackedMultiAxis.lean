import GIR.Complexity.Polynomial.PackedIndexedChunks
import GIR.Complexity.Polynomial.PolyTDenseProduct

/-! All passes share the dense signed mass and encoded-size resource algebra.
The observation proof charges each input coefficient once, even when several
coefficients saturate to the same destination. -/
namespace GIR.Algebra.PackedInteger
open Groundwork
open NumberedPolyTWitness
open GIR.Complexity.PolyTDenseProduct (mass_cons mass_nil mass_le_pow_len len_of_mass)

private abbrev digitMass := GIR.Complexity.PolyTDenseProduct.mass

private theorem observation_mass (w : Nat → Int) (j : Nat) (ds : List Int)
    (hw : ∀ i, (w i).natAbs ≤ 1) :
    (weightedDigits w j ds).natAbs ≤ digitMass ds := by
  induction ds generalizing j with
  | nil => simp [weightedDigits, digitMass]
  | cons d ds ih =>
    rw [weightedDigits, mass_cons]
    have h := Int.natAbs_add_le (d*w j) (weightedDigits w (j+1) ds)
    rw [Int.natAbs_mul] at h
    exact h.trans (Nat.add_le_add
      (by simpa using Nat.mul_le_mul_left d.natAbs (hw j)) (ih (j+1)))

private theorem observation_congr_from (w v : Nat → Int) (j : Nat)
    (ds : List Int) (h : ∀ i, j ≤ i → w i = v i) :
    weightedDigits w j ds = weightedDigits v j ds := by
  induction ds generalizing j with
  | nil => rfl
  | cons d ds ih =>
    rw [weightedDigits, weightedDigits, h j le_rfl,
      ih (j+1) (fun i hi => h i (by omega))]

private theorem observation_attains_mass (j : Nat) (ds : List Int) :
    ∃ w : Nat → Int, (∀ i, (w i).natAbs ≤ 1) ∧
      weightedDigits w j ds = (digitMass ds : Int) := by
  induction ds generalizing j with
  | nil => exact ⟨fun _ => 0, by simp, rfl⟩
  | cons d ds ih =>
    obtain ⟨w, hw, he⟩ := ih (j+1)
    let v : Nat → Int := fun i => if i = j then (if 0 ≤ d then 1 else -1) else w i
    refine ⟨v, ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · by_cases hd : 0 ≤ d <;> simp [v,h,hd]
      · simpa [v,h] using hw i
    · have ht : weightedDigits v (j+1) ds = weightedDigits w (j+1) ds :=
        observation_congr_from _ _ _ _ (fun i hi => by
          have hn : i ≠ j := by omega
          simp [v,hn])
      have hd : d*v j = (d.natAbs : Int) := by
        by_cases h : 0 ≤ d <;> simp [v,h] <;> omega
      rw [weightedDigits, ht, he, hd, mass_cons, Nat.cast_add]

/-- A complete radix pass cannot increase the sum of absolute coefficients. -/
theorem blockPass_mass (c stride n : Nat) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = (guardRadix c*stride)*n) :
    digitMass (blockPass c stride ds) ≤ digitMass ds := by
  obtain ⟨w,hw,he⟩ := observation_attains_mass 0 (blockPass c stride ds)
  have h := observation_mass (w ∘ axisTarget c stride) 0 ds (fun i => hw _)
  rw [← (blockPass_observe c stride n ds w hs hd).2, he] at h
  simpa using h

abbrev ReduceState := Nat × List Int
abbrev ReduceInput := Nat × List Bool × ReduceState

/-- A malformed rectangle is not expanded. Clamp the next stride to the
physical length plus one, even when the input cap is a huge binary integer. -/
def guardedPass (c : Nat) (s : ReduceState) : ReduceState :=
  if 0 < s.1 ∧ s.2.length % (guardRadix c*s.1) = 0 then
    (min (s.1*guardRadix c) (s.2.length+1), boundedBlockPass c s.1 s.2)
  else (min s.1 (s.2.length+1), s.2)

theorem guardedPass_resources (c : Nat) (s : ReduceState) :
    (guardedPass c s).2.length = s.2.length ∧
    digitMass (guardedPass c s).2 ≤ digitMass s.2 ∧
    (guardedPass c s).1 ≤ s.2.length+1 := by
  unfold guardedPass
  split
  · rename_i h
    let n := s.2.length / (guardRadix c*s.1)
    have hd : s.2.length = (guardRadix c*s.1)*n := by
      have he := Nat.mod_add_div s.2.length (guardRadix c*s.1)
      rw [h.2, Nat.zero_add] at he
      exact he.symm
    rw [boundedBlockPass_eq c s.1 n s.2 h.1 hd]
    exact ⟨(blockPass_observe c s.1 n s.2 (fun _ => 0) h.1 hd).1,
      blockPass_mass c s.1 n s.2 h.1 hd, Nat.min_le_right _ _⟩
  · exact ⟨rfl, le_rfl, Nat.min_le_right _ _⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def guardedPass_numbered :
    NumberedPolyTWitness (fun p : Nat × ReduceState => guardedPass p.1 p.2) := by
  unfold guardedPass
  refine ite' (by unfold guardRadix; numbered_fun) (prodMk ?_ ?_) (by numbered_fun)
  · unfold guardRadix
    numbered_fun
  · exact comp boundedBlockPass_numbered (by numbered_fun)

def reduceAllocatedFrom (c : Nat) (axes : List Bool) (s : ReduceState) : ReduceState :=
  axes.foldl (fun s _ => guardedPass c s) s

/-- All prefixes share the original coefficient mass and physical cell count. -/
theorem reduceAllocated_resources (c : Nat) (axes : List Bool) (s : ReduceState)
    (hs : s.1 ≤ s.2.length+1) :
    (reduceAllocatedFrom c axes s).2.length = s.2.length ∧
    digitMass (reduceAllocatedFrom c axes s).2 ≤ digitMass s.2 ∧
    (reduceAllocatedFrom c axes s).1 ≤ s.2.length+1 := by
  induction axes generalizing s with
  | nil => exact ⟨rfl,le_rfl,hs⟩
  | cons b axes ih =>
    have h := guardedPass_resources c s
    have ht := ih (guardedPass c s) (by rw [h.1]; exact h.2.2)
    exact ⟨ht.1.trans h.1, ht.2.1.trans h.2.1, by
      rw [← h.1]; exact ht.2.2⟩

/-- Initial stride one is bounded by every allocation, including the empty list. -/
def reduceAllocated (c : Nat) (axes : List Bool) (ds : List Int) : List Int :=
  (reduceAllocatedFrom c axes (1,ds)).2

/-- On the admitted rectangular shape the clamped stride is exactly the
reference stride, and the compiled pass agrees with the original pass. -/
theorem reduceAllocatedFrom_eq (c stride : Nat) (axes : List Bool) (ds : List Int)
    (hs : 0 < stride) (hd : ds.length = stride*guardRadix c^axes.length*(c+1)) :
    (reduceAllocatedFrom c axes (stride,ds)).2 = blockReduceFrom c stride axes ds := by
  induction axes generalizing stride ds with
  | nil => rfl
  | cons b axes ih =>
    have hR : 0 < guardRadix c := by unfold guardRadix; omega
    let n := guardRadix c^axes.length*(c+1)
    have hn : 0 < n := Nat.mul_pos (Nat.pow_pos hR) (by omega)
    have hd' : ds.length = (guardRadix c*stride)*n := by
      rw [hd, List.length_cons, Nat.pow_succ]
      dsimp [n]
      ac_rfl
    have hm : ds.length % (guardRadix c*stride) = 0 := by
      rw [hd']
      exact Nat.mul_mod_right _ _
    have hstride : stride*guardRadix c ≤ ds.length+1 := by
      rw [hd', Nat.mul_comm stride (guardRadix c)]
      exact (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _)
    have hp := (blockPass_observe c stride n ds (fun _ => 0) hs hd').1
    have hshape : (blockPass c stride ds).length =
        (stride*guardRadix c)*guardRadix c^axes.length*(c+1) := by
      rw [hp, hd']
      dsimp [n]
      ac_rfl
    have hstep : guardedPass c (stride,ds) =
        (stride*guardRadix c, blockPass c stride ds) := by
      unfold guardedPass
      simp only [Prod.fst, Prod.snd, hs, hm, and_self, if_true,
        Nat.min_eq_left hstride, boundedBlockPass_eq c stride n ds hs hd']
    simp only [reduceAllocatedFrom, List.foldl_cons, hstep, blockReduceFrom]
    exact ih _ _ (Nat.mul_pos hs hR) hshape

theorem reduceAllocated_eq (c : Nat) (axes : List Bool) (ds : List Int)
    (hd : ds.length = guardCells c axes.length) :
    reduceAllocated c axes ds = blockReduce c axes ds := by
  apply reduceAllocatedFrom_eq c 1 axes ds (by omega)
  simpa [guardCells,cells] using hd

/-- Compile the complete fold with a polynomial prefix bound in the
original encoding length. Mass never grows; no per-axis exponentiation
of a generic output-size polynomial is used. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def reduceAllocated_numbered :
    NumberedPolyTWitness (fun p : Nat × List Bool × List Int =>
      reduceAllocated p.1 p.2.1 p.2.2) := by
  let Input := Nat × List Bool × List Int
  let step : NumberedPolyTWitness (fun p : Input × ReduceState × Bool =>
      guardedPass p.1.1 p.2.1) :=
    comp guardedPass_numbered (by numbered_fun)
  let B := fun n : Nat => n*(3*(n+1)+7)+3*(n+1)+30
  let hB : PBWitness B := by
    dsimp [B]
    exact ((PBWitness.id'.mul (((PBWitness.const 3).mul
      (PBWitness.id'.add (PBWitness.const 1))).add (PBWitness.const 7))).add
      ((PBWitness.const 3).mul (PBWitness.id'.add (PBWitness.const 1)))).add
      (PBWitness.const 30)
  let w : NumberedPolyTWitness (fun p : Input =>
      reduceAllocatedFrom p.1 p.2.1 (1,p.2.2)) := by
    refine foldlBound (l := fun p : Input => p.2.1)
      (a := fun p : Input => (1,p.2.2))
      (g := fun p s (_ : Bool) => guardedPass p.1 s)
      id'.snd.fst (prodMk (const 1) id'.snd.snd) step ⟨B,hB,?_⟩
    intro p k
    let n := len p
    let s := reduceAllocatedFrom p.1 (p.2.1.take k) (1,p.2.2)
    have hr := reduceAllocated_resources p.1 (p.2.1.take k) (1,p.2.2) (by simp)
    have hlen : len p.2.2 ≤ n := by dsimp [n]; simp only [len_pair]; omega
    have hn : p.2.2.length ≤ n := (length_le_len _).trans hlen
    have hm : digitMass s.2 ≤ 2^n :=
      hr.2.1.trans ((mass_le_pow_len _).trans (Nat.pow_le_pow_right (by decide) hlen))
    have hds := len_of_mass s.2 n hm
    have hs : s.1 ≤ n+1 := hr.2.2.trans (Nat.add_le_add_right hn 1)
    have hbit : Nat.size s.1 ≤ s.1 := Nat.size_le.2 Nat.lt_two_pow_self
    change len s ≤ B n
    rw [len_pair, len_nat]
    have hshape : s.2.length ≤ n := by
      have he : s.2.length = p.2.2.length := hr.1
      rw [he]; exact hn
    have hmul := Nat.mul_le_mul_right (3*(n+1)+7) hshape
    dsimp [B]
    omega
  exact w.snd

#print axioms blockPass_mass
#print axioms guardedPass_resources
#print axioms reduceAllocated_eq
#print axioms reduceAllocated_numbered
end GIR.Algebra.PackedInteger
