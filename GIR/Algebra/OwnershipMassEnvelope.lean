import GIR.Algebra.OwnershipMass

namespace GIR.Algebra

/-- Strictly positive mass majorant: multiplication by a zero-valued
factor cannot erase the budget of its already evaluated sibling. -/
def positiveMassAlgebra : MarkedAlgebra Nat :=
  ⟨1, fun _ z => max 1 z.natAbs, fun _ z n => z.natAbs+n,
    Nat.add,id,Nat.mul⟩

/-- Peak of the local unsigned mass budgets, not merely the masses of
completed operations. The budgets include every accumulator prefix. -/
structure OwnerMassReceipt where
  value : Poly
  peak : Nat

def ownerMassAlgebra (c a : Nat) : MarkedAlgebra OwnerMassReceipt :=
  ⟨⟨[],0⟩,
    fun w z => ⟨quotientInsert c a (List.replicate w 0) z [],z.natAbs⟩,
    fun e z p => ⟨quotientInsert c a e z p.value,max p.peak (z.natAbs+coefficientMass p.value)⟩,
    fun p q => ⟨add p.value q.value,max (max p.peak q.peak) (coefficientMass p.value+coefficientMass q.value)⟩,
    fun p => ⟨neg p.value,p.peak⟩,
    fun p q => ⟨quotientMul c a p.value q.value,max (max p.peak q.peak) (coefficientMass p.value*coefficientMass q.value)⟩⟩

theorem ownerMass_value (c a : Nat) :
    Interpretation (ownerAlgebra c a) (ownerMassAlgebra c a) (fun p q => p = q.value) := by
  constructor
  · rfl
  · intros; rfl
  · intro e z p q h; change quotientInsert c a e z p = quotientInsert c a e z q.value; rw [h]
  · intro p q r s hp hr; change add p r = add q.value s.value; rw [hp,hr]
  · intro p q h; change neg p = neg q.value; rw [h]
  · intro p q r s hp hr; change quotientMul c a p r = quotientMul c a q.value s.value; rw [hp,hr]

/-- The positive envelope dominates the recorded maximum, including local
mass budgets for addition and multiplication, even if an operand vanishes. -/
def MassEnvelope (p : OwnerMassReceipt) (n : Nat) : Prop :=
  coefficientMass p.value ≤ p.peak ∧ p.peak ≤ n ∧ 1 ≤ n

theorem ownerMass_envelope (c a : Nat) :
    Interpretation (ownerMassAlgebra c a) positiveMassAlgebra MassEnvelope := by
  constructor
  · simp [MassEnvelope,ownerMassAlgebra,positiveMassAlgebra,coefficientMass]
  · intro w z
    change coefficientMass (quotientInsert c a (List.replicate w 0) z []) ≤ z.natAbs ∧
      z.natAbs ≤ max 1 z.natAbs ∧ 1 ≤ max 1 z.natAbs
    exact ⟨by simpa [coefficientMass] using ownerInsert_mass c a (List.replicate w 0) z [],
      Nat.le_max_right _ _,Nat.le_max_left _ _⟩
  · intro e z p n h
    rcases h with ⟨hm,hp,hn⟩
    change coefficientMass (quotientInsert c a e z p.value) ≤ max p.peak (z.natAbs+coefficientMass p.value) ∧
      max p.peak (z.natAbs+coefficientMass p.value) ≤ z.natAbs+n ∧ 1 ≤ z.natAbs+n
    refine ⟨Nat.le_trans (ownerInsert_mass c a e z p.value) (Nat.le_max_right _ _),?_,by omega⟩
    exact Nat.max_le.mpr ⟨by omega,Nat.add_le_add_left (Nat.le_trans hm hp) _⟩
  · intro p n q m hp hq
    rcases hp with ⟨hpm,hp,hn⟩
    rcases hq with ⟨hqm,hq,hm⟩
    change coefficientMass (add p.value q.value) ≤ max (max p.peak q.peak) (coefficientMass p.value+coefficientMass q.value) ∧
      max (max p.peak q.peak) (coefficientMass p.value+coefficientMass q.value) ≤ n+m ∧ 1 ≤ n+m
    refine ⟨Nat.le_trans (coefficientMass_add _ _) (Nat.le_max_right _ _),?_,by omega⟩
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,Nat.add_le_add (Nat.le_trans hpm hp) (Nat.le_trans hqm hq)⟩
  · intro p n h
    change coefficientMass (neg p.value) ≤ p.peak ∧ p.peak ≤ n ∧ 1 ≤ n
    rw [coefficientMass_neg]
    exact h
  · intro p n q m hp hq
    rcases hp with ⟨hpm,hp,hn⟩
    rcases hq with ⟨hqm,hq,hm⟩
    change coefficientMass (quotientMul c a p.value q.value) ≤ max (max p.peak q.peak) (coefficientMass p.value*coefficientMass q.value) ∧
      max (max p.peak q.peak) (coefficientMass p.value*coefficientMass q.value) ≤ n*m ∧ 1 ≤ n*m
    have hn' : n ≤ n*m := by simpa using Nat.mul_le_mul_left n hm
    have hm' : m ≤ n*m := by simpa using Nat.mul_le_mul_right m hn
    exact ⟨Nat.le_trans (ownerMul_mass c a p.value q.value) (Nat.le_max_right _ _),
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans hp hn',Nat.le_trans hq hm'⟩,Nat.mul_le_mul (Nat.le_trans hpm hp) (Nat.le_trans hqm hq)⟩,Nat.le_trans hn hn'⟩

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

#print axioms ownerMass_envelope
#print axioms ownerMass_mul_partial_width
end GIR.Algebra
