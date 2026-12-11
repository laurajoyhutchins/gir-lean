import GIR.Complexity.Composition.PolyTContractionRun

/-! Explicit bound on the actual buffer allocator's reachable states.
The budget is a polynomial in the real coefficient-domain size and axis,
not in an assumed unary representation of a binary cap. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra.OwnershipQuotient
open PolyTDenseTraversal PolyTContractionTable PolyTDensePair PolyTTraversal
set_option maxHeartbeats 500000

private theorem cells_mono (c : Nat) {a b : Nat} (h : a ≤ b) : cells c a ≤ cells c b := by
  rw [cells_formula,cells_formula]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

private theorem weights_size (c a : Nat) :
    size (radixWeights c a) ≤ a*(size (cells c a)+1)+1 := by
  induction a with
  | zero => simp [radixWeights,size_list]
  | succ a ih =>
    have hm := size_nat_mono (cells_mono c (show a ≤ a+1 by omega))
    have hi := Nat.mul_le_mul_left a (Nat.add_le_add_right hm 1)
    rw [radixWeights,size_cons,Nat.succ_mul]
    omega

private theorem fill_bounded (n : Nat) (ws : List Nat) (z : TableData) :
    alloc.Reaches (size n + size ws + size z + 2*n+1)
      (ws,List.replicate n 0 ++ z) (.inr (n,ws,z)) n := by
  induction n generalizing z with
  | zero => exact .halt rfl (by change size ((Sum.inr (0,ws,z)) : AllocationState) ≤ _; simp only [size_inr,size_prod,Prod.fst,Prod.snd,Nat.mul_zero,Nat.add_zero]; omega)
  | succ n ih =>
    have h := ih (0::z)
    have hrep : List.replicate n (0 : Int) ++ 0::z = List.replicate (n+1) 0 ++ z := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hrep] at h
    have hn := size_nat_mono (show n ≤ n+1 by omega)
    have hz : size ((0 : Int)::z) = size z+2 := by rw [size_cons]; have h0 : size (0:Int) = 1 := rfl; omega
    apply Reaches.step rfl
    · change size ((Sum.inr (n+1,ws,z)) : AllocationState) ≤ _; simp only [size_inr,size_prod,Prod.fst,Prod.snd]; omega
    · apply h.mono le_rfl
      rw [hz]
      omega

/-- Fixed budget shared by both phases for every partial radix list and
all prefixes of the allocated coefficient buffer. -/
def allocationBudget (c a : Nat) : Nat :=
  size c + size a + size (cells c a) + (a*(size (cells c a)+1)+1) + 2*cells c a+3

private theorem weight_bounded (c n a : Nat) :
    alloc.Reaches (allocationBudget c (a+n))
      (radixWeights c (a+n),List.replicate (cells c (a+n)) 0)
      (.inl (c,n,cells c a,radixWeights c a)) (n+1+cells c (a+n)) := by
  induction n generalizing a with
  | zero =>
    have h := fill_bounded (cells c a) (radixWeights c a) []
    simp only [List.append_nil] at h
    have hw := weights_size c a
    have hz : size ([] : TableData) = 1 := rfl
    rw [hz] at h
    simp only [Nat.add_zero,Nat.zero_add]
    have hh : alloc.Reaches (allocationBudget c a) _ (.inr (cells c a,radixWeights c a,[])) (cells c a) :=
      h.mono le_rfl (by unfold allocationBudget; omega)
    have hs : alloc.Reaches (allocationBudget c a) _ (.inl (c,0,cells c a,radixWeights c a)) (cells c a+1) :=
      .step rfl (by change size ((Sum.inl (c,0,cells c a,radixWeights c a)) : AllocationState) ≤ _; simp only [size_inl,size_prod,Prod.fst,Prod.snd]; unfold allocationBudget; have h0 : size (0:Nat) = 1 := rfl; omega) hh
    exact hs.mono (by omega) le_rfl
  | succ n ih =>
    have h := ih (a+1)
    rw [show a+1+n = a+(n+1) by omega] at h
    have ha : a ≤ a+(n+1) := by omega
    have hn := size_nat_mono (show n+1 ≤ a+(n+1) by omega)
    have hk := size_nat_mono (cells_mono c ha)
    have hw := weights_size c a
    have hb := Nat.mul_le_mul ha (Nat.add_le_add_right hk 1)
    have hs : alloc.Reaches (allocationBudget c (a+(n+1))) _
        (.inl (c,n+1,cells c a,radixWeights c a)) (n+1+cells c (a+(n+1))+1) :=
      .step rfl (by change size ((Sum.inl (c,n+1,cells c a,radixWeights c a)) : AllocationState) ≤ _; simp only [size_inl,size_prod,Prod.fst,Prod.snd]; unfold allocationBudget; omega) h
    exact hs.mono (by omega) le_rfl

/-- The same allocator from v6, now with a concrete step count and
all-state size bound (including its materialized output). -/
theorem alloc_runs_bounded (x : ContractInput) : alloc.Runs x (axis x+1+cells (cap x) (axis x))
    (allocationBudget (cap x) (axis x))
    (radixWeights (cap x) (axis x),(zeroArray (cap x) (axis x)).toList) := by
  have h := weight_bounded (cap x) (axis x) 0
  simpa [alloc,Stepped.Runs,zeroArray,radixWeights,cells] using h

private theorem size_nat_value (n : Nat) : size n ≤ n+1 := by
  rw [size_nat]
  exact Nat.add_le_add_right (Nat.size_le.2 Nat.lt_two_pow_self) _

/-- A deliberately loose polynomial in the admitted physical dimensions.
`cells` is charged as a value, so binary input cannot hide allocation. -/
theorem allocationBudget_le (c a : Nat) :
    allocationBudget c a ≤ (a+5)*(cells c a+3)+a+5 := by
  have hc := (size_nat_value c).trans (by have := cells_base_le c a; omega : c+1 ≤ cells c a)
  have ha := size_nat_value a
  have hD := size_nat_value (cells c a)
  have hm := Nat.mul_le_mul_left a (show size (cells c a)+1 ≤ cells c a+3 by omega)
  unfold allocationBudget
  rw [Nat.add_mul]
  omega

#print axioms alloc_runs_bounded
#print axioms allocationBudget_le
end GIR.Complexity.PolyTContractionRun
