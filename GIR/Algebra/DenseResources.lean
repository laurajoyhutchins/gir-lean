import GIR.Algebra.CoefficientScatter

/-! Resource bounds for the actual dense scatter. These bound magnitudes at
partial accumulators, not just final coefficients after cancellation. -/
namespace GIR.Algebra.OwnershipQuotient

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => natSum n f + f n

theorem natSum_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem natSum_add (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natSum, ih]; omega

theorem natSum_zero (n : Nat) : natSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natSum, ih]

theorem natSum_delta_le (n : Nat) (target : Option Nat) (z : Nat) :
    natSum n (fun i => if target = some i then z else 0) ≤ z := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    simp only [natSum]
    by_cases h : target = some n
    · have hz : natSum n (fun i => if target = some i then z else 0) ≤ natSum n (fun _ => 0) := by
        apply natSum_mono
        intro i hi
        simp [h, show n ≠ i by omega]
      rw [natSum_zero] at hz
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h))]
      omega
    · simpa [h] using ih

def arrayMass (xs : Array Int) : Nat := natSum xs.size (fun i => (arrayRead xs i).natAbs)

theorem scatterStep_mass (xs : Array Int) (target : Option Nat) (z : Int) :
    arrayMass (scatterStep xs target z) ≤ arrayMass xs + z.natAbs := by
  unfold arrayMass
  rw [scatterStep_size]
  calc
    _ ≤ natSum xs.size (fun i => (arrayRead xs i).natAbs + (if target = some i then z.natAbs else 0)) := by
      apply natSum_mono
      intro i hi
      rw [scatterStep_read _ _ _ _ hi]
      by_cases h : target = some i
      · simpa [h] using Int.natAbs_add_le (arrayRead xs i) z
      · simp [h]
    _ = _ + natSum xs.size (fun i => if target = some i then z.natAbs else 0) := natSum_add _ _ _
    _ ≤ _ := Nat.add_le_add_left (natSum_delta_le _ _ _) _

/-- Absolute mass spent by a complete or shortened row. -/
theorem scatterRow_mass (c a : Nat) (right : Array Int) (i : Nat) (v : Int) (n : Nat) (acc : Array Int) :
    arrayMass (scatterRow c a right i v n acc) ≤ arrayMass acc + v.natAbs * natSum n (fun j => (arrayRead right j).natAbs) := by
  induction n generalizing acc with
  | zero => simp [scatterRow, natSum]
  | succ n ih =>
    simp only [scatterRow, pairScatter, natSum, Nat.mul_add]
    have h := ih (scatterStep acc (cellProduct c a i n) (v * arrayRead right n))
    have hs := scatterStep_mass acc (cellProduct c a i n) (v * arrayRead right n)
    rw [Int.natAbs_mul] at hs
    omega

theorem scatterRows_mass (c a : Nat) (left right : Array Int) (n : Nat) (acc : Array Int) :
    arrayMass (scatterRows c a left right n acc) ≤ arrayMass acc +
      natSum n (fun i => (arrayRead left i).natAbs) * natSum (cells c a) (fun j => (arrayRead right j).natAbs) := by
  induction n generalizing acc with
  | zero => simp [scatterRows, natSum]
  | succ n ih =>
    simp only [scatterRows, natSum, Nat.add_mul]
    have h := ih (scatterRow c a right n (arrayRead left n) (cells c a) acc)
    have hs := scatterRow_mass c a right n (arrayRead left n) (cells c a) acc
    omega

theorem natSum_cell_le (n : Nat) (f : Nat → Nat) (i : Nat) (h : i < n) :
    f i ≤ natSum n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [natSum]
    by_cases hi : i < n
    · have hh := ih hi; omega
    · have he : i = n := by omega
      rw [he]; omega

theorem arrayMass_cell_le (xs : Array Int) (i : Nat) (hi : i < xs.size) :
    (arrayRead xs i).natAbs ≤ arrayMass xs := natSum_cell_le xs.size (fun j => (arrayRead xs j).natAbs) i hi

/-- One sign bit and B magnitude bits suffice under the strict mass bound. -/
theorem coefficient_fits (xs : Array Int) (i B : Nat) (hi : i < xs.size)
    (h : arrayMass xs < 2^B) : (arrayRead xs i).natAbs < 2^B :=
  Nat.lt_of_le_of_lt (arrayMass_cell_le xs i hi) h

private theorem arrayMass_replicate_zero (n : Nat) : arrayMass (Array.replicate n 0) = 0 := by
  unfold arrayMass
  simp only [Array.size_replicate]
  have h : natSum n (fun i => (arrayRead (Array.replicate n 0) i).natAbs) ≤ natSum n (fun _ => 0) := by
    apply natSum_mono
    intro i hi
    unfold arrayRead
    rw [Array.getElem?_eq_getElem (by simpa using hi), Array.getElem_replicate]
    decide
  rw [natSum_zero] at h
  omega

/-- The total mass of a convolution is bounded by the product of the input
masses. No multiplicative penalty for the number of zero cells. -/
theorem scatter_mass (c a : Nat) (left right : Array Int)
    (hl : left.size = cells c a) (hr : right.size = cells c a) :
    arrayMass (scatter c a left right) ≤ arrayMass left * arrayMass right := by
  unfold scatter
  have h := scatterRows_mass c a left right (cells c a) (Array.replicate (cells c a) 0)
  rw [arrayMass_replicate_zero, Nat.zero_add] at h
  have hleft : arrayMass left = natSum (cells c a) (fun i => (arrayRead left i).natAbs) := by
    unfold arrayMass; rw [hl]
  have hright : arrayMass right = natSum (cells c a) (fun i => (arrayRead right i).natAbs) := by
    unfold arrayMass; rw [hr]
  rw [hleft, hright]
  exact h

/-- Remaining absolute contribution is a potential for each actual descending
inner-loop update. Cancellation cannot invalidate the reservation. -/
theorem scatterRow_budget_step (c a : Nat) (right : Array Int) (i : Nat) (v : Int)
    (j : Nat) (acc : Array Int) :
    arrayMass (pairScatter c a right i v j acc) +
      v.natAbs * natSum j (fun k => (arrayRead right k).natAbs) ≤
    arrayMass acc + v.natAbs * natSum (j+1) (fun k => (arrayRead right k).natAbs) := by
  have h := scatterStep_mass acc (cellProduct c a i j) (v * arrayRead right j)
  rw [Int.natAbs_mul] at h
  unfold pairScatter
  simp only [natSum, Nat.mul_add]
  omega

/-- A row's remaining absolute contribution simultaneously pays for the
incoming product, the update, and the next row invariant. -/
theorem pairScatter_admitted (c a : Nat) (right : Array Int) (i : Nat) (v : Int)
    (j w : Nat) (acc : Array Int)
    (h : arrayMass acc + v.natAbs * natSum (j+1) (fun k => (arrayRead right k).natAbs) < 2^w) :
    arrayMass acc + (v * arrayRead right j).natAbs < 2^w ∧
    arrayMass (pairScatter c a right i v j acc) +
      v.natAbs * natSum j (fun k => (arrayRead right k).natAbs) < 2^w := by
  refine ⟨?_, Nat.lt_of_le_of_lt (scatterRow_budget_step c a right i v j acc) h⟩
  rw [Int.natAbs_mul]
  simp only [natSum, Nat.mul_add] at h
  omega

/-- The exact premises of the backend update and the next row invariant.
No separate per-coefficient overflow proof is needed in the controller. -/
theorem pairScatter_service_admitted (c a : Nat) (right : Array Int) (i : Nat) (v : Int)
    (j w : Nat) (acc : Array Int) (hd : acc.size = cells c a)
    (h : arrayMass acc + v.natAbs * natSum (j+1) (fun k => (arrayRead right k).natAbs) < 2^w) :
    (∀ k, cellProduct c a i j = some k → k < acc.size) ∧
    arrayMass acc + (v * arrayRead right j).natAbs < 2^w ∧
    (pairScatter c a right i v j acc).size = cells c a ∧
    arrayMass (pairScatter c a right i v j acc) +
      v.natAbs * natSum j (fun k => (arrayRead right k).natAbs) < 2^w := by
  obtain ⟨hfit,hnext⟩ := pairScatter_admitted c a right i v j w acc h
  refine ⟨?_,hfit,?_,hnext⟩
  · intro k hk
    rw [hd]
    exact cellProduct_lt c a i j k hk
  · exact (scatterStep_size acc (cellProduct c a i j) (v * arrayRead right j)).trans hd

#print axioms pairScatter_admitted
#print axioms pairScatter_service_admitted

/-- Complete-row potential, compatible with the inner-loop reservation. -/
theorem scatterRows_budget_step (c a : Nat) (left right : Array Int) (i : Nat) (acc : Array Int) :
    arrayMass (scatterRow c a right i (arrayRead left i) (cells c a) acc) +
      natSum i (fun k => (arrayRead left k).natAbs) * natSum (cells c a) (fun k => (arrayRead right k).natAbs) ≤
    arrayMass acc + natSum (i+1) (fun k => (arrayRead left k).natAbs) * natSum (cells c a) (fun k => (arrayRead right k).natAbs) := by
  have h := scatterRow_mass c a right i (arrayRead left i) (cells c a) acc
  simp only [natSum, Nat.add_mul]
  omega

private theorem natSum_cast (n : Nat) (f : Nat → Nat) :
    (Int.ofNat (natSum n f)) = cellSum n (fun i => Int.ofNat (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (↑(natSum n f + f n) : Int) = cellSum n (fun i => Int.ofNat (f i)) + Int.ofNat (f n)
    rw [Int.natCast_add]
    exact congrArg (fun x : Int => x + Int.ofNat (f n)) ih

/-- Dual observation of total absolute mass. Reuse the existing sparse
`observe_natAbs_le_mass` theorem with this witness, rather than reprove
sparse mass bounds in the dense layer. -/
theorem mass_observation (c a : Nat) (xs : Array Int) (p : Poly)
    (h : Refines c a xs p) :
    ∃ w : Exponent → Int, (∀ e, (w e).natAbs ≤ 1) ∧
      (observe w p).natAbs = arrayMass xs := by
  let sign : Nat → Int := fun i => if arrayRead xs i < 0 then -1 else 1
  refine ⟨pull c a sign, ?_, ?_⟩
  · intro e
    unfold pull
    cases project c a e <;> simp [sign] <;> split <;> decide
  · have hm : Int.ofNat (arrayMass xs) = observe (pull c a sign) p := by
      rw [dense_observe]
      unfold arrayMass
      rw [h.1, natSum_cast]
      apply cellSum_congr
      intro i hi
      have hv : read c a (dense c a p) i = arrayRead xs i := by
        rw [← h.2]
        simp [read, hi, arrayTable]
      rw [hv]
      unfold sign
      change (↑(arrayRead xs i).natAbs : Int) = (if arrayRead xs i < 0 then -1 else 1) * arrayRead xs i
      split
      · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; simp
      · rw [Int.ofNat_natAbs_of_nonneg (by omega)]; simp
    rw [← hm]
    rfl

/-- Existing rectangular producer envelopes can bound dense allocation
without a new asymptotic argument. G is the old degree reserve. -/
theorem cells_le_existing_envelope (c a u n G M : Nat)
    (hc : c ≤ 3*n) (ha : a < u) (hG : 3*n+1 ≤ G) (hM : (G+1)^u ≤ M) :
    cells c a ≤ M :=
  Nat.le_trans (cells_le_rectangular c a u n hc ha)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) u) hM)

/-- Exact shape of the already proposed `producerDegree` in #187, without
importing the outstanding complexity branch or duplicating its uniform proof. -/
theorem cells_le_producer_rectangle (c axis u n m r k M : Nat)
    (hc : c ≤ 3*n) (ha : axis < u) (hr : 0 < r) (hk : 0 < k)
    (hM : (r*(4*(n+m+1)*(2*k*(3*(n+m+1))))+1)^u ≤ M) :
    cells c axis ≤ M := by
  apply cells_le_existing_envelope c axis u n (r*(4*(n+m+1)*(2*k*(3*(n+m+1))))) M hc ha _ hM
  have h1 : 3*(n+m+1) ≤ 2*k*(3*(n+m+1)) := by
    have h := Nat.mul_le_mul_right (3*(n+m+1)) (show 1 ≤ 2*k by omega)
    simpa using h
  have h2 : 2*k*(3*(n+m+1)) ≤ 4*(n+m+1)*(2*k*(3*(n+m+1))) := by
    have h := Nat.mul_le_mul_right (2*k*(3*(n+m+1))) (show 1 ≤ 4*(n+m+1) by omega)
    simpa using h
  have h3 : 4*(n+m+1)*(2*k*(3*(n+m+1))) ≤ r*(4*(n+m+1)*(2*k*(3*(n+m+1)))) := by
    have h := Nat.mul_le_mul_right (4*(n+m+1)*(2*k*(3*(n+m+1)))) (show 1 ≤ r by omega)
    simpa using h
  omega

#print axioms mass_observation
#print axioms scatter_mass
#print axioms coefficient_fits
#print axioms scatterRow_budget_step
#print axioms scatterRows_budget_step
#print axioms cells_le_producer_rectangle
#print axioms scatterStep_mass
#print axioms scatterRow_mass
#print axioms scatterRows_mass
#print axioms cells_le_existing_envelope

example : arrayMass (scatter 1 0 #[2,3] #[4,-2]) = 16 := by decide
example : arrayMass (scatter 1 0 #[0,3] #[0,-2]) = 0 := by decide
example : arrayMass (scatterStep #[7,-4] (some 0) (-7)) = 4 := by decide
/-- Readout needs only the contiguous suffix of the bounded array. -/
def ownedSuffix (c a : Nat) (xs : Array Int) : List Int :=
  xs.toList.drop (cells c a-(c+1))

private theorem list_take_sum (xs : List Int) (n : Nat) (h : n ≤ xs.length) :
    (xs.take n).sum = cellSum n (fun i => (xs[i]?).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, ih (by omega), cellSum, List.getElem?_eq_getElem (by omega)]
    simp

private theorem list_suffix_sum (xs : List Int) (b n : Nat) (h : b+n = xs.length) :
    (xs.drop b).sum = cellSum n (fun i => (xs[b+i]?).getD 0) := by
  have hl : (xs.drop b).length = n := by simp; omega
  have he := list_take_sum (xs.drop b) n (by omega)
  rw [List.take_of_length_le (by omega : (xs.drop b).length ≤ n)] at he
  simpa only [List.getElem?_drop] using he

theorem ownedSuffix_length (c a : Nat) (xs : Array Int) (h : xs.size = cells c a) :
    (ownedSuffix c a xs).length = c+1 := by
  have hb := cells_base_le c a
  simp [ownedSuffix,h]
  omega

theorem ownedSuffix_value (c a : Nat) (xs : Array Int) (h : xs.size = cells c a) :
    (ownedSuffix c a xs).sum = ownedTable c a (arrayTable c a xs) := by
  let b := cells c a-(c+1)
  have hb : b+(c+1) = cells c a := Nat.sub_add_cancel (cells_base_le c a)
  have ht : b+(c+1) = xs.toList.length := by simpa [h] using hb
  unfold ownedSuffix ownedTable
  rw [list_suffix_sum _ b (c+1) ht]
  apply cellSum_congr
  intro i hi
  have hidx : b+i < cells c a := by omega
  simp [read,hidx,arrayTable,arrayRead,b]

private theorem list_take_mass (xs : List Int) (n : Nat) (h : n ≤ xs.length) :
    ((xs.take n).map Int.natAbs).sum = natSum n (fun i => ((xs[i]?).getD 0).natAbs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append, ih (by omega), natSum, List.getElem?_eq_getElem (by omega)]
    simp

theorem arrayMass_toList (xs : Array Int) : (xs.toList.map Int.natAbs).sum = arrayMass xs := by
  have h := list_take_mass xs.toList xs.size (by simp)
  rw [List.take_of_length_le (by simp : xs.toList.length ≤ xs.size)] at h
  simpa [arrayMass,arrayRead] using h

theorem ownedSuffix_mass (c a : Nat) (xs : Array Int) :
    ((ownedSuffix c a xs).map Int.natAbs).sum ≤ arrayMass xs := by
  rw [← arrayMass_toList]
  have h := congrArg (fun l : List Int => (l.map Int.natAbs).sum) (List.take_append_drop (cells c a-(c+1)) xs.toList)
  simp only [List.map_append,List.sum_append] at h
  unfold ownedSuffix
  omega

#print axioms ownedSuffix_length
#print axioms ownedSuffix_value
#print axioms arrayMass_toList
#print axioms ownedSuffix_mass

end GIR.Algebra.OwnershipQuotient
