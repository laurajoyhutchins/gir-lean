import GIR.Complexity.Polynomial.OwnershipEncoding

namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

private theorem compareFactor_pos (a b : Nat) : 1 ≤ comparisonFactor a b := by
  simp [comparisonFactor]

/-- Lift encoded equality scans over the unchanged addition fold. -/
def encodedOwnerAdd (b : Nat) (p q : Poly) : Poly × Nat :=
  foldReceipt (fun acc t => encodedInsertReceipt b t.1 t.2 acc) p q

theorem encodedOwnerAdd_bound (c a b : Nat) (p q : Poly)
    (hp : OwnerStorage c a p) (hq : OwnerStorage c a q) (hb : c+1 < 2^b) :
    OwnerStorage c a (encodedOwnerAdd b p q).1 ∧
      (encodedOwnerAdd b p q).2 ≤ (comparisonFactor a b*(ownerSlots c a+1)+1)*q.length := by
  unfold encodedOwnerAdd
  apply foldReceipt_invariant_cost _ (OwnerStorage c a) _ p q hp
  intro t ht acc ha
  have hk := ownerKeys_shape c a t.1 (hq.2 t ht)
  have he : ∀ n ∈ t.1, n < 2^b := fun n hn => Nat.lt_of_le_of_lt (hk.2 n hn) hb
  have hacc : ∀ v ∈ acc, ∀ n ∈ v.1, n < 2^b := fun v hv n hn =>
    Nat.lt_of_le_of_lt ((ownerKeys_shape c a v.1 (ha.2 v hv)).2 n hn) hb
  refine ⟨?_,?_⟩
  · rw [encodedInsertReceipt_value b t.1 t.2 acc he hacc]
    exact ownerStorage_insert t.1 t.2 acc (hq.2 t ht) ha
  · have h := encodedInsertReceipt_cost b t.1 t.2 acc
    rw [hk.1] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ownerStorage_length ha) 1))

/-- A row and a complete product replay with encoded comparisons. -/
def encodedOwnerRow (c a b : Nat) (e : Exponent) (z : Int) (q acc : Poly) : Poly × Nat :=
  foldReceipt (fun d t => encodedOwnerInsert c a b (List.zipWith (·+·) e t.1) (z*t.2) d) acc q

def encodedOwnerMul (c a b : Nat) (p q : Poly) : Poly × Nat :=
  foldReceipt (fun acc t => encodedOwnerRow c a b t.1 t.2 q acc) [] p

theorem encodedOwnerRow_bound (c a b : Nat) (e : Exponent) (z : Int) (q acc : Poly)
    (ha : OwnerStorage c a acc) (hb : c+1 < 2^b) :
    OwnerStorage c a (encodedOwnerRow c a b e z q acc).1 ∧
      (encodedOwnerRow c a b e z q acc).2 ≤ (comparisonFactor a b*(ownerSlots c a+1)+1)*q.length :=
  foldReceipt_invariant_cost _ (OwnerStorage c a) _ acc q ha
    (fun t _ d hd => encodedOwnerInsert_bound c a b _ _ d hd hb)

theorem encodedOwnerMul_bound (c a b : Nat) (p q : Poly) (hb : c+1 < 2^b) :
    OwnerStorage c a (encodedOwnerMul c a b p q).1 ∧
      (encodedOwnerMul c a b p q).2 ≤ ((comparisonFactor a b*(ownerSlots c a+1)+1)*q.length+1)*p.length :=
  foldReceipt_invariant_cost _ (OwnerStorage c a) _ [] p (by simp [OwnerStorage])
    (fun t _ d hd => encodedOwnerRow_bound c a b t.1 t.2 q d hd hb)

/-- Invariant-aware value bridge for the shared fold; the old unconditional
foldReceipt_value cannot express encoded equality's width preconditions. -/
theorem foldReceipt_value_on (step : C → X → C × Nat) (f : C → X → C)
    (Q : C → Prop) (xs : List X) (acc : C) (ha : Q acc)
    (h : ∀ x ∈ xs, ∀ v, Q v → (step v x).1 = f v x ∧ Q (step v x).1) :
    (foldReceipt step acc xs).1 = xs.foldl f acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have hh := h x (by simp) acc ha
    simp only [foldReceipt,List.foldl_cons]
    rw [ih (step acc x).1 hh.2 (fun y hy => h y (List.mem_cons_of_mem _ hy)),hh.1]

theorem encodedOwnerAdd_value (c a b : Nat) (p q : Poly)
    (hp : OwnerStorage c a p) (hq : OwnerStorage c a q) (hb : c+1 < 2^b) :
    (encodedOwnerAdd b p q).1 = add p q := by
  unfold encodedOwnerAdd add
  apply foldReceipt_value_on _ _ (OwnerStorage c a) q p hp
  intro t ht acc ha
  have hk := ownerKeys_shape c a t.1 (hq.2 t ht)
  have hv := encodedInsertReceipt_value b t.1 t.2 acc
    (fun n hn => Nat.lt_of_le_of_lt (hk.2 n hn) hb)
    (fun v hv n hn => Nat.lt_of_le_of_lt ((ownerKeys_shape c a v.1 (ha.2 v hv)).2 n hn) hb)
  exact ⟨hv, hv.symm ▸ ownerStorage_insert t.1 t.2 acc (hq.2 t ht) ha⟩

theorem encodedOwnerRow_value (c a b : Nat) (e : Exponent) (z : Int) (q acc : Poly)
    (ha : OwnerStorage c a acc) (hb : c+1 < 2^b) :
    (encodedOwnerRow c a b e z q acc).1 = q.foldl (fun d (f,v) =>
      quotientInsert c a (List.zipWith (·+·) e f) (z*v) d) acc := by
  unfold encodedOwnerRow
  apply foldReceipt_value_on _ _ (OwnerStorage c a) q acc ha
  intro t _ht d hd
  exact ⟨encodedOwnerInsert_value c a b _ _ d hd hb, (encodedOwnerInsert_bound c a b _ _ d hd hb).1⟩

theorem encodedOwnerMul_value (c a b : Nat) (p q : Poly) (hb : c+1 < 2^b) :
    (encodedOwnerMul c a b p q).1 = quotientMul c a p q := by
  unfold encodedOwnerMul quotientMul
  apply foldReceipt_value_on _ _ (OwnerStorage c a) p [] (by simp [OwnerStorage])
  intro t ht d hd
  exact ⟨encodedOwnerRow_value c a b t.1 t.2 q d hd hb, (encodedOwnerRow_bound c a b t.1 t.2 q d hd hb).1⟩

/-- A profile counting framed comparison visits and fold transitions.
Coefficient operations and constructing/copying encodings are not charged. -/
def encodedOwnerCharges (c a b : Nat) : AlgebraCharges Poly :=
  ⟨0,fun w z => (encodedOwnerInsert c a b (List.replicate w 0) z []).2,
    fun e z p => (encodedOwnerInsert c a b e z p).2,
    fun p q => (encodedOwnerAdd b p q).2,List.length,
    fun p q => (encodedOwnerMul c a b p q).2,List.length⟩

/-- A factor multiplying the previous structural ceiling. -/
theorem encodedOwnerCharges_reachable (c a b : Nat) (hb : c+1 < 2^b) :
    ReachableCharges (ownerAlgebra c a) (encodedOwnerCharges c a b) (OwnerStorage c a)
      (comparisonFactor a b*ownerChargeCeiling c a) := by
  let S := ownerSlots c a
  let F := comparisonFactor a b
  let K := ownerChargeCeiling c a
  have hF : 1 ≤ F := compareFactor_pos a b
  have hS : S+1 ≤ K := by simp [K,ownerChargeCeiling,S] <;> omega
  have hAdd : (S+2)*S ≤ K := by simp [K,ownerChargeCeiling,S] <;> omega
  have hMul : ((S+2)*S+1)*S ≤ K := by simp [K,ownerChargeCeiling,S] <;> omega
  have hstep : F*(S+1)+1 ≤ F*(S+2) := by
    calc
      _ ≤ F*(S+1)+F := Nat.add_le_add_left hF _
      _ = _ := (Nat.mul_succ F (S+1)).symm
  have hrow : (F*(S+1)+1)*S ≤ F*((S+2)*S) := by
    calc
      _ ≤ (F*(S+2))*S := Nat.mul_le_mul_right S hstep
      _ = _ := Nat.mul_assoc F (S+2) S
  have hout : ((F*(S+1)+1)*S+1)*S ≤ F*(((S+2)*S+1)*S) := by
    calc
      _ ≤ (F*((S+2)*S)+F)*S := Nat.mul_le_mul_right S (Nat.add_le_add hrow hF)
      _ = (F*((S+2)*S+1))*S := congrArg (fun n => n*S) (Nat.mul_succ F ((S+2)*S)).symm
      _ = _ := Nat.mul_assoc F ((S+2)*S+1) S
  have hz : OwnerStorage c a [] := by simp [OwnerStorage]
  constructor
  · exact ⟨hz,Nat.zero_le _⟩
  · intro w z
    have h := encodedOwnerInsert_bound c a b (List.replicate w 0) z [] hz hb
    refine ⟨?_,Nat.le_trans h.2 (Nat.mul_le_mul_left F hS)⟩
    rw [encodedOwnerInsert_value c a b _ _ [] hz hb] at h
    exact h.1
  · intro e z p hp
    have h := encodedOwnerInsert_bound c a b e z p hp hb
    refine ⟨?_,Nat.le_trans h.2 (Nat.mul_le_mul_left F hS)⟩
    rw [encodedOwnerInsert_value c a b e z p hp hb] at h
    exact h.1
  · intro p q hp hq
    have h := encodedOwnerAdd_bound c a b p q hp hq hb
    refine ⟨?_,Nat.le_trans h.2 (Nat.le_trans (Nat.mul_le_mul_left _ (ownerStorage_length hq)) (Nat.le_trans hrow (Nat.mul_le_mul_left F hAdd)))⟩
    rw [encodedOwnerAdd_value c a b p q hp hq hb] at h
    exact h.1
  · intro p hp
    refine ⟨(ownerStorage_interpretation c a).neg [] p hp,?_⟩
    have h := Nat.mul_le_mul_right K hF
    simp only [Nat.one_mul] at h
    exact Nat.le_trans (ownerStorage_length hp) (Nat.le_trans (Nat.le_trans (Nat.le_succ S) hS) h)
  · intro p q hp hq
    have h := encodedOwnerMul_bound c a b p q hb
    have hm := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left (F*(S+1)+1) (ownerStorage_length hq)) 1) (ownerStorage_length hp)
    refine ⟨?_,Nat.le_trans h.2 (Nat.le_trans hm (Nat.le_trans hout (Nat.mul_le_mul_left F hMul)))⟩
    rw [encodedOwnerMul_value c a b p q hb] at h
    exact h.1

theorem encodedOwnerContraction_charge_le (s : Scheme I H) (eta gamma : H)
    (axis cap b : Nat) (m : Mask) (hb : cap+1 < 2^b) :
    (contractionReceipt (ownerAlgebra cap axis) (encodedOwnerCharges cap axis b) s eta gamma axis m).charge ≤
      comparisonFactor axis b*ownerChargeCeiling cap axis*(contractionCalls s eta gamma axis m).total := by
  have h := (contractionWith_related (reachable_charge_interpretation _ _ _ _
    (encodedOwnerCharges_reachable cap axis b hb)) s eta gamma axis m).2
  change _ ≤ comparisonFactor axis b*ownerChargeCeiling cap axis*
    (contractionReceipt (ownerAlgebra cap axis) (encodedOwnerCharges cap axis b) s eta gamma axis m).calls.total at h
  rw [contractionReceipt_calls] at h
  exact h

#print axioms encodedOwnerMul_value
#print axioms encodedOwnerCharges_reachable
#print axioms encodedOwnerContraction_charge_le
end GIR.Complexity
