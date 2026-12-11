import GIR.Complexity.Polynomial.OwnershipComparisonReceipt
import GIR.Counting.StaticMassWidthBounds

/-! Weighted signed coefficient events on the actual quotient folds.
An insertion charges one addition only on a matching key. Every product
pair charges one multiplication, even when projection discards the term.
The shared fold receipt also charges one per fold transition. No claim about
binary encoding, normalization or finite-machine execution is made here. -/
namespace GIR.Complexity
open GIR.Algebra GIR.Counting GIR.Scheme GIR.RobustRetrieval

/-- Single structural replay of insertion: one signed addition at the
first matching key, including cancellation to zero. -/
def signedInsertEvents (A : Nat) (e : Exponent) (z : Int) : Poly → Poly × Nat
  | [] => (insertTerm e z [],0)
  | (f,v)::ps =>
    if e == f then
      let sum := z+v
      (if sum == 0 then ps else (e,sum)::ps,A)
    else
      let r := signedInsertEvents A e z ps
      ((f,v)::r.1,r.2)

theorem signedInsertEvents_value (A : Nat) (e : Exponent) (z : Int) (p : Poly) :
    (signedInsertEvents A e z p).1 = insertTerm e z p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    by_cases h : e = f <;> simp [signedInsertEvents,insertTerm,h,ih]

theorem signedInsertEvents_bound (A : Nat) (e : Exponent) (z : Int) (p : Poly) :
    (signedInsertEvents A e z p).2 ≤ A := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons t p ih =>
    rcases t with ⟨f,v⟩
    simp only [signedInsertEvents]
    split
    · exact Nat.le_refl _
    · exact ih

def signedOwnerInsertEvents (c a A : Nat) (e : Exponent) (z : Int) (p : Poly) : Poly × Nat :=
  match ownerKey c a e with
  | none => (p,0)
  | some k => signedInsertEvents A k z p

theorem signedOwnerInsert_value (c a A : Nat) (e : Exponent) (z : Int) (p : Poly) :
    (signedOwnerInsertEvents c a A e z p).1 = quotientInsert c a e z p := by
  cases h : ownerKey c a e <;> simp [signedOwnerInsertEvents,quotientInsert,h,signedInsertEvents_value]

theorem signedOwnerInsert_bound (c a A : Nat) (e : Exponent) (z : Int) (p : Poly) :
    (signedOwnerInsertEvents c a A e z p).2 ≤ A := by
  cases h : ownerKey c a e with
  | none => simp [signedOwnerInsertEvents,h]
  | some k => simpa [signedOwnerInsertEvents,h] using signedInsertEvents_bound A k z p

def signedAddEvents (A : Nat) (p q : Poly) : Poly × Nat :=
  foldReceipt (fun d t => signedInsertEvents A t.1 t.2 d) p q

theorem signedAddEvents_value (A : Nat) (p q : Poly) : (signedAddEvents A p q).1 = add p q := by
  unfold signedAddEvents add
  apply foldReceipt_value
  intro d t
  rcases t with ⟨e,z⟩
  exact signedInsertEvents_value A e z d

theorem signedAddEvents_bound (A : Nat) (p q : Poly) :
    (signedAddEvents A p q).2 ≤ (A+1)*q.length := by
  exact (foldReceipt_invariant_cost _ (fun _ : Poly => True) A p q trivial
    (fun t _ d _ => ⟨trivial,signedInsertEvents_bound A t.1 t.2 d⟩)).2

def signedOwnerPairEvents (c a A M : Nat) (e : Exponent) (z : Int) (d : Poly) (t : Exponent × Int) : Poly × Nat :=
  let r := signedOwnerInsertEvents c a A (List.zipWith (·+·) e t.1) (z*t.2) d
  (r.1,r.2+M)

def signedOwnerRowEvents (c a A M : Nat) (e : Exponent) (z : Int) (q acc : Poly) : Poly × Nat :=
  foldReceipt (signedOwnerPairEvents c a A M e z) acc q

def signedOwnerMulEvents (c a A M : Nat) (p q : Poly) : Poly × Nat :=
  foldReceipt (fun d t => signedOwnerRowEvents c a A M t.1 t.2 q d) [] p

theorem signedOwnerRowEvents_value (c a A M : Nat) (e : Exponent) (z : Int) (q acc : Poly) :
    (signedOwnerRowEvents c a A M e z q acc).1 = q.foldl (fun d (f,v) =>
      quotientInsert c a (List.zipWith (·+·) e f) (z*v) d) acc := by
  apply foldReceipt_value
  intro d t
  rcases t with ⟨f,v⟩
  exact signedOwnerInsert_value c a A _ _ d

theorem signedOwnerMulEvents_value (c a A M : Nat) (p q : Poly) :
    (signedOwnerMulEvents c a A M p q).1 = quotientMul c a p q := by
  apply foldReceipt_value
  intro d t
  rcases t with ⟨e,z⟩
  exact signedOwnerRowEvents_value c a A M e z q d

theorem signedOwnerRowEvents_bound (c a A M : Nat) (e : Exponent) (z : Int) (q acc : Poly) :
    (signedOwnerRowEvents c a A M e z q acc).2 ≤ (A+M+1)*q.length := by
  exact (foldReceipt_invariant_cost _ (fun _ : Poly => True) (A+M) acc q trivial
    (fun t _ d _ => ⟨trivial,Nat.add_le_add_right (signedOwnerInsert_bound c a A _ _ d) M⟩)).2

theorem signedOwnerMulEvents_bound (c a A M : Nat) (p q : Poly) :
    (signedOwnerMulEvents c a A M p q).2 ≤ ((A+M+1)*q.length+1)*p.length := by
  exact (foldReceipt_invariant_cost _ (fun _ : Poly => True) ((A+M+1)*q.length) [] p trivial
    (fun t _ d _ => ⟨trivial,signedOwnerRowEvents_bound c a A M t.1 t.2 q d⟩)).2

/-- Weighted coefficient arithmetic events and fold transitions. Negation
is charged one per stored coefficient. Constants are inserted into empty storage. -/
def signedEventCharges (c a A M : Nat) : AlgebraCharges Poly :=
  ⟨0,fun _ _ => 0,fun e z p => (signedOwnerInsertEvents c a A e z p).2,
    fun p q => (signedAddEvents A p q).2,List.length,
    fun p q => (signedOwnerMulEvents c a A M p q).2,List.length⟩

def signedEventCeiling (c a A M : Nat) : Nat :=
  let S := ownerSlots c a
  ((A+M+1)*S+1)*S + (A+1)*S + A + S

theorem signedEventCharges_reachable (c a A M : Nat) :
    ReachableCharges (ownerAlgebra c a) (signedEventCharges c a A M) (OwnerStorage c a)
      (signedEventCeiling c a A M) := by
  let S := ownerSlots c a
  let K := signedEventCeiling c a A M
  have hA : A ≤ K := by simp [K,signedEventCeiling] <;> omega
  have hS : S ≤ K := by simp [K,signedEventCeiling,S] <;> omega
  have hAdd : (A+1)*S ≤ K := by simp [K,signedEventCeiling,S] <;> omega
  have hMul : ((A+M+1)*S+1)*S ≤ K := by simp [K,signedEventCeiling,S] <;> omega
  have h := ownerStorage_interpretation c a
  constructor
  · exact ⟨h.zero,Nat.zero_le _⟩
  · intro w z; exact ⟨h.constant w z,Nat.zero_le _⟩
  · intro e z p hp
    exact ⟨h.insert e z [] p hp,Nat.le_trans (signedOwnerInsert_bound c a A e z p) hA⟩
  · intro p q hp hq
    exact ⟨h.add [] p [] q hp hq,Nat.le_trans (signedAddEvents_bound A p q)
      (Nat.le_trans (Nat.mul_le_mul_left _ (ownerStorage_length hq)) hAdd)⟩
  · intro p hp
    exact ⟨h.neg [] p hp,Nat.le_trans (ownerStorage_length hp) hS⟩
  · intro p q hp hq
    exact ⟨h.mul [] p [] q hp hq,Nat.le_trans (signedOwnerMulEvents_bound c a A M p q)
      (Nat.le_trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (ownerStorage_length hq)) 1)
        (ownerStorage_length hp)) hMul)⟩

theorem signedEventContraction_charge_le (s : Scheme I H) (eta gamma : H)
    (axis cap A M : Nat) (m : Mask) :
    (contractionReceipt (ownerAlgebra cap axis) (signedEventCharges cap axis A M) s eta gamma axis m).charge ≤
      signedEventCeiling cap axis A M*(contractionCalls s eta gamma axis m).total := by
  have h := (contractionWith_related (reachable_charge_interpretation _ _ _ _
    (signedEventCharges_reachable cap axis A M)) s eta gamma axis m).2
  change _ ≤ signedEventCeiling cap axis A M*
    (contractionReceipt (ownerAlgebra cap axis) (signedEventCharges cap axis A M) s eta gamma axis m).calls.total at h
  rw [contractionReceipt_calls] at h
  exact h

/-- The comparison and signed-event charges compose arithmetically.
The two receipts are accounting views of the same quotient operations;
this sum does not charge an implementation that executes both replays. -/
theorem ownerCombined_event_charge_le (s : Scheme I H) (eta gamma : H)
    (axis cap b A M : Nat) (m : Mask) (hb : cap+1 < 2^b) :
    (contractionReceipt (ownerAlgebra cap axis) (encodedOwnerCharges cap axis b) s eta gamma axis m).charge +
      (contractionReceipt (ownerAlgebra cap axis) (signedEventCharges cap axis A M) s eta gamma axis m).charge ≤
    (comparisonFactor axis b*ownerChargeCeiling cap axis + signedEventCeiling cap axis A M)*
      (contractionCalls s eta gamma axis m).total := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (encodedOwnerContraction_charge_le s eta gamma axis cap b m hb)
    (signedEventContraction_charge_le s eta gamma axis cap A M m)

/-- Numerical specialization to the source-event ceilings in #8.
This proves the arithmetic inequality, not a representation refinement
of the signed bit routines; that obligation belongs to the signed adapter. -/
def signedAddWidthBudget (B : Nat) : Nat := 13*(B+1)
def signedMulWidthBudget (B : Nat) : Nat := 40*(B+1)*(B+B+1)

theorem ownerDimension_width_and_events (s : Scheme I H) (eta gamma : H)
    (axis cap b L : Nat) (m : Mask) (hb : cap+1 < 2^b)
    (hL : ∀ z ∈ s.incidences.zip m, staticLinearWidth s eta z.1 ≤ L) :
    let W := dimensionWidth s.variables.length s.predicates.length s.incidences.length s.colors L
    (ownerContractionMassReceipt s eta gamma axis cap m).peak < 2^W ∧
      (contractionReceipt (ownerAlgebra cap axis) (encodedOwnerCharges cap axis b) s eta gamma axis m).charge +
        (contractionReceipt (ownerAlgebra cap axis) (signedEventCharges cap axis (signedAddWidthBudget W) (signedMulWidthBudget W)) s eta gamma axis m).charge ≤
        (comparisonFactor axis b*ownerChargeCeiling cap axis + signedEventCeiling cap axis (signedAddWidthBudget W) (signedMulWidthBudget W))*
          (contractionCalls s eta gamma axis m).total :=
  ⟨ownerContraction_dimension_peak s eta gamma axis cap L m hL,
    ownerCombined_event_charge_le s eta gamma axis cap b _ _ m hb⟩

example : signedInsertEvents 7 [0] (-3) [([0],3)] = ([],7) := by decide
example : signedInsertEvents 7 [1] 2 [([0],3)] = ([([0],3),([1],2)],0) := by decide
example : (signedOwnerMulEvents 0 0 7 11 [([0],3)] [([0],-2)]).2 = 13 := by decide
example : (signedOwnerMulEvents 0 0 7 11 [([0],3)] [([1],-2)]).2 = 13 := by decide

#print axioms ownerDimension_width_and_events
#print axioms signedOwnerMulEvents_value
#print axioms signedEventCharges_reachable
#print axioms signedEventContraction_charge_le
end GIR.Complexity
