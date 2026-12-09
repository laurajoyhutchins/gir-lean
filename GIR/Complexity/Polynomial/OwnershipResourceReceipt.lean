import GIR.Algebra.ReachableCharges
import GIR.Algebra.OwnershipSupport
import GIR.Complexity.Polynomial.CommonResourceReceipt

namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

/-- Structural replay of projected insertion. Discard has no insertion
visits; projection, comparisons and coefficient arithmetic are uncharged. -/
def ownerInsertReceipt (c a : Nat) (e : Exponent) (z : Int) (p : Poly) : Poly × Nat :=
  match ownerKey c a e with
  | none => (p,0)
  | some k => insertReceipt k z p

theorem ownerInsertReceipt_value (c a : Nat) (e : Exponent) (z : Int) (p : Poly) :
    (ownerInsertReceipt c a e z p).1 = quotientInsert c a e z p := by
  cases h : ownerKey c a e <;> simp [ownerInsertReceipt,quotientInsert,h,insertReceipt_value]

theorem ownerInsertReceipt_bound (c a : Nat) (e : Exponent) (z : Int) (p : Poly)
    (hp : OwnerStorage c a p) :
    OwnerStorage c a (ownerInsertReceipt c a e z p).1 ∧
      (ownerInsertReceipt c a e z p).2 ≤ ownerSlots c a + 1 := by
  refine ⟨?_,?_⟩
  · rw [ownerInsertReceipt_value]
    exact (ownerStorage_interpretation c a).insert e z [] p hp
  · cases h : ownerKey c a e with
    | none => simp [ownerInsertReceipt,h]
    | some k =>
      simp only [ownerInsertReceipt,h]
      exact Nat.le_trans (insertReceipt_cost_le k z p) (Nat.add_le_add_right (ownerStorage_length hp) 1)

theorem ownerAddReceipt_bound (c a : Nat) (p q : Poly)
    (hp : OwnerStorage c a p) (hq : OwnerStorage c a q) :
    OwnerStorage c a (addReceipt p q).1 ∧
      (addReceipt p q).2 ≤ (ownerSlots c a+2)*q.length := by
  unfold addReceipt
  apply foldReceipt_invariant_cost _ (OwnerStorage c a) (ownerSlots c a+1) p q hp
  intro t ht acc ha
  refine ⟨?_,?_⟩
  · rw [insertReceipt_value]
    exact ownerStorage_insert t.1 t.2 acc (hq.2 t ht) ha
  · exact Nat.le_trans (insertReceipt_cost_le _ _ _) (Nat.add_le_add_right (ownerStorage_length ha) 1)

def ownerRowReceipt (c a : Nat) (e : Exponent) (z : Int) (q acc : Poly) : Poly × Nat :=
  foldReceipt (fun b t => ownerInsertReceipt c a (List.zipWith (·+·) e t.1) (z*t.2) b) acc q

theorem ownerRowReceipt_value (c a : Nat) (e : Exponent) (z : Int) (q acc : Poly) :
    (ownerRowReceipt c a e z q acc).1 = q.foldl (fun b (f,v) =>
      quotientInsert c a (List.zipWith (·+·) e f) (z*v) b) acc :=
  by
    unfold ownerRowReceipt
    apply foldReceipt_value
    intro b t
    rcases t with ⟨f,v⟩
    exact ownerInsertReceipt_value c a _ _ b

theorem ownerRowReceipt_bound (c a : Nat) (e : Exponent) (z : Int) (q acc : Poly)
    (ha : OwnerStorage c a acc) :
    OwnerStorage c a (ownerRowReceipt c a e z q acc).1 ∧
      (ownerRowReceipt c a e z q acc).2 ≤ (ownerSlots c a+2)*q.length := by
  unfold ownerRowReceipt
  exact foldReceipt_invariant_cost _ (OwnerStorage c a) (ownerSlots c a+1) acc q ha
    (fun t _ b hb => ownerInsertReceipt_bound c a _ _ b hb)

def ownerMulReceipt (c a : Nat) (p q : Poly) : Poly × Nat :=
  foldReceipt (fun acc t => ownerRowReceipt c a t.1 t.2 q acc) [] p

theorem ownerMulReceipt_value (c a : Nat) (p q : Poly) :
    (ownerMulReceipt c a p q).1 = quotientMul c a p q := by
  unfold ownerMulReceipt quotientMul
  apply foldReceipt_value
  intro acc t
  rcases t with ⟨e,z⟩
  exact ownerRowReceipt_value c a e z q acc

theorem ownerMulReceipt_bound (c a : Nat) (p q : Poly) :
    OwnerStorage c a (ownerMulReceipt c a p q).1 ∧
      (ownerMulReceipt c a p q).2 ≤ ((ownerSlots c a+2)*q.length+1)*p.length := by
  unfold ownerMulReceipt
  exact foldReceipt_invariant_cost _ (OwnerStorage c a) ((ownerSlots c a+2)*q.length) [] p
    (by simp [OwnerStorage]) (fun t _ acc ha => ownerRowReceipt_bound c a t.1 t.2 q acc ha)

def ownerStructuralCharges (c a : Nat) : AlgebraCharges Poly :=
  ⟨0, fun w z => (ownerInsertReceipt c a (List.replicate w 0) z []).2,
    fun e z p => (ownerInsertReceipt c a e z p).2,
    fun p q => (addReceipt p q).2, List.length,
    fun p q => (ownerMulReceipt c a p q).2, List.length⟩

/-- A single uniform structural charge ceiling on legal operands. The
extra terms cover all primitives even in the empty-domain boundary. -/
def ownerChargeCeiling (c a : Nat) : Nat :=
  let S := ownerSlots c a
  ((S+2)*S+1)*S + (S+2)*S + S + 1

theorem ownerCharges_reachable (c a : Nat) :
    ReachableCharges (ownerAlgebra c a) (ownerStructuralCharges c a)
      (OwnerStorage c a) (ownerChargeCeiling c a) := by
  let S := ownerSlots c a
  let B := ownerChargeCeiling c a
  have hS : S+1 ≤ B := by simp [B,ownerChargeCeiling,S] <;> omega
  have hAdd : (S+2)*S ≤ B := by simp [B,ownerChargeCeiling,S] <;> omega
  have hMul : ((S+2)*S+1)*S ≤ B := by simp [B,ownerChargeCeiling,S] <;> omega
  have hz : OwnerStorage c a [] := by simp [OwnerStorage]
  constructor
  · exact ⟨hz, Nat.zero_le _⟩
  · intro w z
    have h := ownerInsertReceipt_bound c a (List.replicate w 0) z [] hz
    refine ⟨?_, Nat.le_trans h.2 hS⟩
    rw [ownerInsertReceipt_value] at h
    exact h.1
  · intro e z p hp
    have h := ownerInsertReceipt_bound c a e z p hp
    refine ⟨?_,Nat.le_trans h.2 hS⟩
    rw [ownerInsertReceipt_value] at h
    exact h.1
  · intro p q hp hq
    have h := ownerAddReceipt_bound c a p q hp hq
    refine ⟨?_, Nat.le_trans h.2 (Nat.le_trans (Nat.mul_le_mul_left (S+2) (ownerStorage_length hq)) hAdd)⟩
    rw [addReceipt_value] at h
    exact h.1
  · intro p hp
    refine ⟨(ownerStorage_interpretation c a).neg [] p hp, Nat.le_trans (ownerStorage_length hp) ?_⟩
    exact Nat.le_trans (Nat.le_succ S) hS
  · intro p q hp hq
    have h := ownerMulReceipt_bound c a p q
    have hb := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left (S+2) (ownerStorage_length hq)) 1) (ownerStorage_length hp)
    refine ⟨?_, Nat.le_trans h.2 (Nat.le_trans hb hMul)⟩
    rw [ownerMulReceipt_value] at h
    exact h.1

theorem ownerContraction_charge_le (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (contractionReceipt (ownerAlgebra cap axis) (ownerStructuralCharges cap axis) s eta gamma axis m).charge ≤
      ownerChargeCeiling cap axis * (contractionCalls s eta gamma axis m).total := by
  have h := (contractionWith_related (reachable_charge_interpretation _ _ _ _
    (ownerCharges_reachable cap axis)) s eta gamma axis m).2
  change (contractionReceipt (ownerAlgebra cap axis) (ownerStructuralCharges cap axis) s eta gamma axis m).charge ≤
    ownerChargeCeiling cap axis * (contractionReceipt (ownerAlgebra cap axis) (ownerStructuralCharges cap axis) s eta gamma axis m).calls.total at h
  rwa [contractionReceipt_calls] at h

/-- Compute the value and the structural charge in one replay of each primitive. -/
def ownerReplayAlgebra (c a : Nat) : MarkedAlgebra (AlgebraReceipt Poly) :=
  ⟨AlgebraReceipt.leaf List.length [] {zeros := 1} 0,
    fun w z =>
      let r := ownerInsertReceipt c a (List.replicate w 0) z []
      AlgebraReceipt.leaf List.length r.1 {constants := 1} r.2,
    fun e z p =>
      let r := ownerInsertReceipt c a e z p.value
      AlgebraReceipt.unary List.length p r.1 {inserts := 1} r.2,
    fun p q =>
      let r := addReceipt p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {adds := 1} r.2,
    fun p => AlgebraReceipt.unary List.length p (neg p.value) {negs := 1} p.value.length,
    fun p q =>
      let r := ownerMulReceipt c a p.value q.value
      AlgebraReceipt.binary List.length p q r.1 {muls := 1} r.2⟩

theorem ownerReplay_interpretation (c a : Nat) :
    Interpretation (ownerReplayAlgebra c a) (receiptAlgebra (ownerAlgebra c a) (ownerStructuralCharges c a)) Eq := by
  constructor
  · rfl
  · intro w z
    simp [ownerReplayAlgebra,receiptAlgebra,ownerStructuralCharges,ownerAlgebra,ownerInsertReceipt_value]
  · intro e z p q h
    subst q
    simp [ownerReplayAlgebra,receiptAlgebra,ownerStructuralCharges,ownerAlgebra,ownerInsertReceipt_value]
  · intro p q r s hp hr
    subst q; subst s
    simp [ownerReplayAlgebra,receiptAlgebra,ownerStructuralCharges,ownerAlgebra,addReceipt_value]
  · intro p q h; subst q; rfl
  · intro p q r s hp hr
    subst q; subst s
    simp [ownerReplayAlgebra,receiptAlgebra,ownerStructuralCharges,ownerAlgebra,ownerMulReceipt_value]

theorem ownerReplayContraction_eq (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    contractionWith (ownerReplayAlgebra cap axis) s eta gamma axis m =
      contractionReceipt (ownerAlgebra cap axis) (ownerStructuralCharges cap axis) s eta gamma axis m :=
  contractionWith_related (ownerReplay_interpretation cap axis) s eta gamma axis m

theorem ownerReplayContraction_bound (s : Scheme I H) (eta gamma : H) (axis cap : Nat) (m : Mask) :
    (contractionWith (ownerReplayAlgebra cap axis) s eta gamma axis m).charge ≤
      ownerChargeCeiling cap axis * (contractionCalls s eta gamma axis m).total := by
  rw [ownerReplayContraction_eq]
  exact ownerContraction_charge_le s eta gamma axis cap m

#print axioms ownerReplayContraction_eq
#print axioms ownerReplayContraction_bound
#print axioms ownerInsertReceipt_bound
#print axioms ownerAddReceipt_bound
#print axioms ownerMulReceipt_bound
#print axioms ownerCharges_reachable
#print axioms ownerContraction_charge_le
end GIR.Complexity
