import GIR.Algebra.Interpretation
import GIR.Algebra.PolynomialMass

/-! Logical algebra-call accounting and reusable mass interpretation.
A charge is a supplied model, not a physical machine-step theorem. -/
namespace GIR.Algebra

structure AlgebraCalls where
  zeros : Nat := 0
  constants : Nat := 0
  inserts : Nat := 0
  adds : Nat := 0
  negs : Nat := 0
  muls : Nat := 0
  deriving Repr, DecidableEq

namespace AlgebraCalls

def plus (p q : AlgebraCalls) : AlgebraCalls :=
  ⟨p.zeros+q.zeros,p.constants+q.constants,p.inserts+q.inserts,
    p.adds+q.adds,p.negs+q.negs,p.muls+q.muls⟩

def total (p : AlgebraCalls) : Nat :=
  p.zeros+p.constants+p.inserts+p.adds+p.negs+p.muls

end AlgebraCalls

/-- Counts logical calls in the construction, not the internal operations
of a backend nor the traversal that constructs its arguments. -/
def callAlgebra : MarkedAlgebra AlgebraCalls :=
  ⟨{zeros := 1}, fun _ _ => {constants := 1},
    fun _ _ p => p.plus {inserts := 1},
    fun p q => (p.plus q).plus {adds := 1},
    fun p => p.plus {negs := 1},
    fun p q => (p.plus q).plus {muls := 1}⟩

/-- Local charges depend on the actual backend operands. The size function
measures one algebra value, not a live heap or tape configuration. -/
structure AlgebraCharges (A : Type) where
  zero : Nat
  constant : Nat → Int → Nat
  insert : Exponent → Int → A → Nat
  add : A → A → Nat
  neg : A → Nat
  mul : A → A → Nat
  size : A → Nat

structure AlgebraReceipt (A : Type) where
  value : A
  calls : AlgebraCalls
  charge : Nat
  largestValue : Nat
  deriving Repr

namespace AlgebraReceipt

def leaf (size : A → Nat) (value : A) (calls : AlgebraCalls) (charge : Nat) : AlgebraReceipt A :=
  ⟨value,calls,charge,size value⟩

def unary (size : A → Nat) (p : AlgebraReceipt A) (value : A)
    (calls : AlgebraCalls) (charge : Nat) : AlgebraReceipt A :=
  ⟨value,p.calls.plus calls,p.charge+charge,max p.largestValue (size value)⟩

def binary (size : A → Nat) (p q : AlgebraReceipt A) (value : A)
    (calls : AlgebraCalls) (charge : Nat) : AlgebraReceipt A :=
  ⟨value,(p.calls.plus q.calls).plus calls,p.charge+q.charge+charge,
    max (max p.largestValue q.largestValue) (size value)⟩

end AlgebraReceipt

/-- Reuse the actual construction without inserting metering branches in
its decoder, clause, cluster or contraction logic. -/
def receiptAlgebra (a : MarkedAlgebra A) (c : AlgebraCharges A) : MarkedAlgebra (AlgebraReceipt A) :=
  ⟨AlgebraReceipt.leaf c.size a.zero {zeros := 1} c.zero,
    fun w z => AlgebraReceipt.leaf c.size (a.constant w z) {constants := 1} (c.constant w z),
    fun e z p => AlgebraReceipt.unary c.size p (a.insert e z p.value) {inserts := 1} (c.insert e z p.value),
    fun p q => AlgebraReceipt.binary c.size p q (a.add p.value q.value) {adds := 1} (c.add p.value q.value),
    fun p => AlgebraReceipt.unary c.size p (a.neg p.value) {negs := 1} (c.neg p.value),
    fun p q => AlgebraReceipt.binary c.size p q (a.mul p.value q.value) {muls := 1} (c.mul p.value q.value)⟩

theorem receipt_value_interpretation (a : MarkedAlgebra A) (c : AlgebraCharges A) :
    Interpretation a (receiptAlgebra a c) (fun p q => p = q.value) := by
  constructor
  · rfl
  · intros; rfl
  · intro e z p q h; change a.insert e z p = a.insert e z q.value; rw [h]
  · intro p q r s hp hr; change a.add p r = a.add q.value s.value; rw [hp,hr]
  · intro p q h; change a.neg p = a.neg q.value; rw [h]
  · intro p q r s hp hr; change a.mul p r = a.mul q.value s.value; rw [hp,hr]

theorem receipt_calls_interpretation (a : MarkedAlgebra A) (c : AlgebraCharges A) :
    Interpretation (receiptAlgebra a c) callAlgebra (fun p q => p.calls = q) := by
  constructor
  · rfl
  · intros; rfl
  · intro e z p q h; change p.calls.plus _ = q.plus _; rw [h]
  · intro p q r s hp hr; change (p.calls.plus r.calls).plus _ = (q.plus s).plus _; rw [hp,hr]
  · intro p q h; change p.calls.plus _ = q.plus _; rw [h]
  · intro p q r s hp hr; change (p.calls.plus r.calls).plus _ = (q.plus s).plus _; rw [hp,hr]

theorem receipt_size_interpretation (a : MarkedAlgebra A) (c : AlgebraCharges A) :
    Interpretation a (receiptAlgebra a c) (fun _ q => c.size q.value ≤ q.largestValue) := by
  constructor
  · exact Nat.le_refl _
  · intros; exact Nat.le_refl _
  · intros; exact Nat.le_max_right _ _
  · intros; exact Nat.le_max_right _ _
  · intros; exact Nat.le_max_right _ _
  · intros; exact Nat.le_max_right _ _

/-- Unit charge sanity check: one charge per logical primitive call. -/
def unitCharges (size : A → Nat) : AlgebraCharges A :=
  ⟨1,fun _ _ => 1,fun _ _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ _ => 1,size⟩

theorem calls_total_plus (p q : AlgebraCalls) : (p.plus q).total = p.total + q.total := by
  simp [AlgebraCalls.plus,AlgebraCalls.total]; omega

theorem unit_receipt_interpretation (a : MarkedAlgebra A) (size : A → Nat) :
    Interpretation a (receiptAlgebra a (unitCharges size)) (fun _ q => q.charge = q.calls.total) := by
  constructor
  · rfl
  · intros; rfl
  · intro e z p q h
    change q.charge + 1 = (q.calls.plus {inserts := 1}).total
    rw [calls_total_plus,h]; rfl
  · intro p q r s hp hr
    change q.charge+s.charge+1 = ((q.calls.plus s.calls).plus {adds := 1}).total
    rw [calls_total_plus,calls_total_plus,hp,hr]; rfl
  · intro p q h
    change q.charge+1 = (q.calls.plus {negs := 1}).total
    rw [calls_total_plus,h]; rfl
  · intro p q r s hp hr
    change q.charge+s.charge+1 = ((q.calls.plus s.calls).plus {muls := 1}).total
    rw [calls_total_plus,calls_total_plus,hp,hr]; rfl

/-- Charge only multiplication, with a fixed charge per call. Useful for
counting the candidate pairs in a fixed-size dense convolution. -/
def mulOnlyCharges (size : A → Nat) (B : Nat) : AlgebraCharges A :=
  ⟨0,fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun _ => 0,fun _ _ => B,size⟩

theorem mul_only_interpretation (a : MarkedAlgebra A) (size : A → Nat) (B : Nat) :
    Interpretation a (receiptAlgebra a (mulOnlyCharges size B))
      (fun _ q => q.charge = B*q.calls.muls) := by
  constructor
  · simp [receiptAlgebra,AlgebraReceipt.leaf,mulOnlyCharges]
  · intros; simp [receiptAlgebra,AlgebraReceipt.leaf,mulOnlyCharges]
  · intro e z p q h
    change q.charge+0 = B*(q.calls.muls+0)
    simpa using h
  · intro p q r s hp hr
    change q.charge+s.charge+0 = B*((q.calls.muls+s.calls.muls)+0)
    simp [hp,hr,Nat.mul_add]
  · intro p q h
    change q.charge+0 = B*(q.calls.muls+0)
    simpa using h
  · intro p q r s hp hr
    change q.charge+s.charge+B = B*((q.calls.muls+s.calls.muls)+1)
    simp [hp,hr,Nat.mul_add]

/-- Per-operation charge ceiling, to be proved by each backend. This
is not itself an operational cost or a uniform complexity assumption. -/
structure ChargesBounded (c : AlgebraCharges A) (B : Nat) : Prop where
  zero : c.zero ≤ B
  constant : ∀ w z, c.constant w z ≤ B
  insert : ∀ e z p, c.insert e z p ≤ B
  add : ∀ p q, c.add p q ≤ B
  neg : ∀ p, c.neg p ≤ B
  mul : ∀ p q, c.mul p q ≤ B

theorem bounded_charge_interpretation (a : MarkedAlgebra A) (c : AlgebraCharges A)
    (B : Nat) (h : ChargesBounded c B) :
    Interpretation a (receiptAlgebra a c) (fun _ q => q.charge ≤ B*q.calls.total) := by
  constructor
  · simpa [receiptAlgebra,AlgebraReceipt.leaf,AlgebraCalls.total] using h.zero
  · intro w z; simpa [receiptAlgebra,AlgebraReceipt.leaf,AlgebraCalls.total] using h.constant w z
  · intro e z p q hq
    change q.charge + c.insert e z q.value ≤ B*(q.calls.plus {inserts := 1}).total
    rw [calls_total_plus,Nat.mul_add]
    exact Nat.add_le_add hq (by simpa [AlgebraCalls.total] using h.insert e z q.value)
  · intro p q r s hq hs
    change q.charge+s.charge+c.add q.value s.value ≤ B*((q.calls.plus s.calls).plus {adds := 1}).total
    rw [calls_total_plus,calls_total_plus,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add hq hs) (by simpa [AlgebraCalls.total] using h.add q.value s.value)
  · intro p q hq
    change q.charge+c.neg q.value ≤ B*(q.calls.plus {negs := 1}).total
    rw [calls_total_plus,Nat.mul_add]
    exact Nat.add_le_add hq (by simpa [AlgebraCalls.total] using h.neg q.value)
  · intro p q r s hq hs
    change q.charge+s.charge+c.mul q.value s.value ≤ B*((q.calls.plus s.calls).plus {muls := 1}).total
    rw [calls_total_plus,calls_total_plus,Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add hq hs) (by simpa [AlgebraCalls.total] using h.mul q.value s.value)

/-- Upper bound on unsigned coefficient mass. Reuses the already proved
sparse insertion and product prefix laws. Cancellation only decreases it. -/
def massAlgebra : MarkedAlgebra Nat :=
  ⟨0,fun _ z => z.natAbs,fun _ z n => z.natAbs+n,Nat.add,id,Nat.mul⟩

theorem sparse_mass_interpretation :
    Interpretation sparseAlgebra massAlgebra (fun p n => coefficientMass p ≤ n) := by
  constructor
  · exact Nat.le_refl _
  · intro w z; change coefficientMass (scalar w z) ≤ z.natAbs; rw [coefficientMass_scalar]; exact Nat.le_refl _
  · intro e z p n hp
    exact Nat.le_trans (coefficientMass_insert e z p) (Nat.add_le_add_left hp _)
  · intro p n q m hp hq
    exact Nat.le_trans (coefficientMass_add p q) (Nat.add_le_add hp hq)
  · intro p n hp; change coefficientMass (neg p) ≤ n; rwa [coefficientMass_neg]
  · intro p n q m hp hq
    exact Nat.le_trans (coefficientMass_mul p q) (Nat.mul_le_mul hp hq)

#print axioms receipt_value_interpretation
#print axioms receipt_calls_interpretation
#print axioms unit_receipt_interpretation
#print axioms mul_only_interpretation
#print axioms bounded_charge_interpretation
#print axioms sparse_mass_interpretation
end GIR.Algebra
