import GIR.Algebra.OwnershipMass

namespace GIR.Algebra

/-- Strictly positive mass majorant: multiplication by a zero-valued
factor cannot erase the budget of its already evaluated sibling. -/
def positiveMassAlgebra : MarkedAlgebra Nat :=
  ⟨1, fun _ z => max 1 z.natAbs, fun _ z n => z.natAbs+n,
    Nat.add,id,Nat.mul⟩

/-- Peak of the local unsigned mass budgets, not merely the masses of
completed operations. The budgets include every accumulator prefix. -/
structure MassReceipt (A : Type) where
  value : A
  peak : Nat

abbrev OwnerMassReceipt := MassReceipt Poly

def peakMassAlgebra (a : MarkedAlgebra A) (mass : A → Nat) : MarkedAlgebra (MassReceipt A) :=
  ⟨⟨a.zero,0⟩,
    fun w z => ⟨a.constant w z,z.natAbs⟩,
    fun e z p => ⟨a.insert e z p.value,max p.peak (z.natAbs+mass p.value)⟩,
    fun p q => ⟨a.add p.value q.value,max (max p.peak q.peak) (mass p.value+mass q.value)⟩,
    fun p => ⟨a.neg p.value,p.peak⟩,
    fun p q => ⟨a.mul p.value q.value,max (max p.peak q.peak) (mass p.value*mass q.value)⟩⟩

def ownerMassAlgebra (c a : Nat) : MarkedAlgebra OwnerMassReceipt :=
  peakMassAlgebra (ownerAlgebra c a) coefficientMass

theorem peakMass_value (a : MarkedAlgebra A) (mass : A → Nat) :
    Interpretation a (peakMassAlgebra a mass) (fun p q => p = q.value) := by
  constructor
  · rfl
  · intros; rfl
  · intro e z p q h; change a.insert e z p = a.insert e z q.value; rw [h]
  · intro p q r s hp hr; change a.add p r = a.add q.value s.value; rw [hp,hr]
  · intro p q h; change a.neg p = a.neg q.value; rw [h]
  · intro p q r s hp hr; change a.mul p r = a.mul q.value s.value; rw [hp,hr]

theorem ownerMass_value (c a : Nat) :
    Interpretation (ownerAlgebra c a) (ownerMassAlgebra c a) (fun p q => p = q.value) :=
  peakMass_value _ _

/-- The positive envelope dominates the recorded maximum, including local
mass budgets for addition and multiplication, even if an operand vanishes. -/
def PeakEnvelope (mass : A → Nat) (p : MassReceipt A) (n : Nat) : Prop :=
  mass p.value ≤ p.peak ∧ p.peak ≤ n ∧ 1 ≤ n

abbrev MassEnvelope := PeakEnvelope coefficientMass

/-- The local completed-operation laws are precisely the existing
mass interpretation. No second sparse or dense expression traversal. -/
theorem peakMass_envelope (a : MarkedAlgebra A) (mass : A → Nat)
    (laws : Interpretation a massAlgebra (fun p n => mass p ≤ n)) :
    Interpretation (peakMassAlgebra a mass) positiveMassAlgebra (PeakEnvelope mass) := by
  constructor
  · exact ⟨laws.zero, Nat.zero_le 1, Nat.le_refl 1⟩
  · intro w z
    exact ⟨laws.constant w z,Nat.le_max_right _ _,Nat.le_max_left _ _⟩
  · intro e z p n h
    rcases h with ⟨hm,hp,hn⟩
    change mass (a.insert e z p.value) ≤ max p.peak (z.natAbs+mass p.value) ∧
      max p.peak (z.natAbs+mass p.value) ≤ z.natAbs+n ∧ 1 ≤ z.natAbs+n
    refine ⟨Nat.le_trans (laws.insert e z p.value (mass p.value) (Nat.le_refl _)) (Nat.le_max_right _ _),?_,by omega⟩
    exact Nat.max_le.mpr ⟨by omega,Nat.add_le_add_left (Nat.le_trans hm hp) _⟩
  · intro p n q m hp hq
    rcases hp with ⟨hpm,hp,hn⟩
    rcases hq with ⟨hqm,hq,hm⟩
    change mass (a.add p.value q.value) ≤ max (max p.peak q.peak) (mass p.value+mass q.value) ∧
      max (max p.peak q.peak) (mass p.value+mass q.value) ≤ n+m ∧ 1 ≤ n+m
    refine ⟨Nat.le_trans (laws.add p.value (mass p.value) q.value (mass q.value)
      (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_max_right _ _),?_,by omega⟩
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,Nat.add_le_add (Nat.le_trans hpm hp) (Nat.le_trans hqm hq)⟩
  · intro p n h
    exact ⟨laws.neg p.value p.peak h.1,h.2⟩
  · intro p n q m hp hq
    rcases hp with ⟨hpm,hp,hn⟩
    rcases hq with ⟨hqm,hq,hm⟩
    change mass (a.mul p.value q.value) ≤ max (max p.peak q.peak) (mass p.value*mass q.value) ∧
      max (max p.peak q.peak) (mass p.value*mass q.value) ≤ n*m ∧ 1 ≤ n*m
    have hn' : n ≤ n*m := by simpa using Nat.mul_le_mul_left n hm
    have hm' : m ≤ n*m := by simpa using Nat.mul_le_mul_right m hn
    exact ⟨Nat.le_trans (laws.mul p.value (mass p.value) q.value (mass q.value)
        (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_max_right _ _),
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hp hn',Nat.le_trans hq hm'⟩,Nat.mul_le_mul (Nat.le_trans hpm hp) (Nat.le_trans hqm hq)⟩,Nat.le_trans hn hn'⟩

theorem ownerMass_envelope (c a : Nat) :
    Interpretation (ownerMassAlgebra c a) positiveMassAlgebra MassEnvelope :=
  peakMass_envelope _ _ (owner_mass_interpretation c a)

/-- Both operands and every partial product row fit the parent peak budget. -/
theorem ownerMass_mul_partial_width (c a : Nat) (p q : OwnerMassReceipt)
    (pre rest : Poly) (e : Exponent) (z : Int) (j B : Nat) (t : Exponent × Int)
    (hp : p.value = pre ++ (e,z)::rest)
    (ht : t ∈ (q.value.take j).foldl (fun d (f,v) =>
      quotientInsert c a (List.zipWith (·+·) e f) (z*v) d) (quotientMul c a pre q.value))
    (hb : ((ownerMassAlgebra c a).mul p q).peak < 2^B) : t.2.natAbs < 2^B := by
  apply ownerMul_partial_row_width c a pre q.value rest e z j B t ht
  rw [← hp]
  exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hb

#print axioms peakMass_envelope
#print axioms ownerMass_envelope
#print axioms ownerMass_mul_partial_width
end GIR.Algebra
