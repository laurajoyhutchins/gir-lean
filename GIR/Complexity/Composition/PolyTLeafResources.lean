import GIR.Complexity.Composition.PolyTLeafRun
import GIR.Complexity.Representation.EncodedSize

/-! Uniform charge of the actual leaf wrapper. Once the dense body
supplies its resource witness, no extra preparation or multiplicity
resource premise remains. The uniform exponent is in the original n. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.SAT.Occurrence PolyTOccurrenceRun PolyTScheduledWidth
set_option maxHeartbeats 500000

/-- Occurrence-copy input construction has a fixed polynomial size bound,
including every original and copied ambient variable. -/
theorem preparationInput_size : ∃ B : Nat → Nat, PB B ∧ ∀ x : Input, size (preparationInput x) ≤ B (size x) := by
  obtain ⟨B,hB,_,hb⟩ := EncodedSize.poly_size_bound preparationInput_poly
  exact ⟨B,hB,hb⟩

/-- Quantified resource obligation for the only remaining computational
phase, the prepared-data dense body. The premise applies to actual
scheduled prepared outputs, not a hypothetical oracle or preloaded
external data. -/
def TerminalSize (C : Nat) (x : Input) : Prop :=
  let r := reduce x.1.length x.2
  r.n ≤ C*(scheduleScale x.1.length)^4*x.1.length ∧ r.formula.length ≤ 2*r.n+1

/-- Terminal formulas must be valid and satisfy the scheduled size bound. -/
abbrev AdmittedTerminal (C : Nat) (x : Input) : Prop :=
  validInput (originalVariableCount x) x.2 = true ∧ TerminalSize C x

/-- Reference count of the original terminal formula. -/
abbrev leafModelCount (x : Input) : Nat :=
  (models (originalVariableCount x) x.2).length

/-- Reference count before restoring the unused-variable multiplicity. -/
abbrev reducedLeafModelCount (x : Input) : Nat :=
  (models (reduce (originalVariableCount x) x.2).n
    (reduce (originalVariableCount x) x.2).formula).length

abbrev leafInputBase (x : Input) : Nat := size x + 2

/-- The prepared body counts the reduced formula exactly within the
same original-input resource envelope used by the complete leaf. -/
def DenseRunBound (D : DenseBody) (C : Nat) : Prop :=
  ExactSubexponentialOn D (AdmittedTerminal C) expected reducedLeafModelCount
    originalVariableCount leafInputBase

/-- The full leaf run, from unreduced terminal CNF, inherits a fixed
polynomial times a sublinear exponential from the dense phase. -/
theorem leaf_exact_subexponential_of_dense_bound
    (D : DenseBody) (C : Nat) (hd : DenseRunBound D C) :
    ExactSubexponentialOn (machine D) (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase := by
  obtain ⟨K,d,H,hH,hp⟩ := PolyTPreparationRun.preparation_exact_subexponential
  obtain ⟨J,e,G,hG,hq⟩ := hd
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  let P := fun n : Nat => K*(B n+2)^d
  let Q := fun n : Nat => J*(n+2)^e
  have hP : PB P := (PB.const K).mul ((hB.add (PB.const 2)).pow d)
  have hQ : PB Q := (PB.const J).mul ((PB.id'.add (PB.const 2)).pow e)
  have hA : PB (fun n => P n+Q n+n+2) := (((hP.add hQ).add PB.id').add (PB.const 2))
  obtain ⟨c,hc⟩ := hA
  have hmax : SublinearExponent (fun n => max (H n) (G n)) :=
    sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (sublinearExponent_add hH hG)
  refine ⟨c,c,fun n => max (H n) (G n),hmax,?_⟩
  intro x hAdmitted
  obtain ⟨hv, hterminal⟩ := hAdmitted
  obtain ⟨T,S,hprep,hT,hS⟩ := hp (preparationInput x)
  obtain ⟨U,V,hdense,hU,hV⟩ := hq x ⟨hv, hterminal⟩
  change T ≤ K*(size (preparationInput x)+2)^d*2^(H x.1.length) at hT
  change S ≤ K*(size (preparationInput x)+2)^d*2^(H x.1.length) at hS
  let W := 2^(max (H x.1.length) (G x.1.length))
  have h1 : 1 ≤ W := Nat.two_pow_pos _
  have hH' : 2^(H x.1.length) ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hG' : 2^(G x.1.length) ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  have hp' : K*(size (preparationInput x)+2)^d ≤ P (size x) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hsize x) 2) _)
  have hT' := hT.trans (Nat.mul_le_mul hp' hH')
  have hS' := hS.trans (Nat.mul_le_mul hp' hH')
  have hU' : U ≤ Q (size x)*W := hU.trans (Nat.mul_le_mul_left _ hG')
  have hV' : V ≤ Q (size x)*W := hV.trans (Nat.mul_le_mul_left _ hG')
  have hW := Nat.mul_le_mul_left (size x+2) h1
  have hA' : (P (size x)+Q (size x)+size x+2)*W ≤ c*(size x+2)^c*W := by
    exact Nat.mul_le_mul_right _ ((hc (size x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have hphase : T+1+U ≤ (P (size x)+Q (size x)+size x+2)*W ∧
      size x+max S V+1 ≤ (P (size x)+Q (size x)+size x+2)*W := by
    rw [show P (size x)+Q (size x)+size x+2 = P (size x)+Q (size x)+(size x+2) by omega, Nat.add_mul,Nat.add_mul]
    rw [Nat.mul_one] at hW
    have hh : max S V ≤ P (size x)*W+Q (size x)*W := max_le (by omega) (by omega)
    omega
  exact ⟨T+1+U,size x+max S V+1,leaf_returns_modelCount D x hv hprep hdense,
    hphase.1.trans hA',hphase.2.trans hA'⟩

/-- The full leaf run, from unreduced terminal CNF, inherits a fixed
polynomial times a sublinear exponential from the dense phase. -/
def leafCompositionShape (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (H G : Nat → Nat) : Prop :=
  ∃ p : Nat, ∃ Hd Gd : Nat → Nat, shape Hd Gd ∧
    H = (fun n => max (PolyTHintKeys.keyExponent n) (Hd n)) ∧
    G = (fun n => max (p*PolyTHintKeys.keyExponent n) (Gd n))

def leafCompositionShapeAt (p : Nat) (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (H G : Nat → Nat) : Prop :=
  ∃ Hd Gd : Nat → Nat, shape Hd Gd ∧
    H = (fun n => max (PolyTHintKeys.keyExponent n) (Hd n)) ∧
    G = (fun n => max (p*PolyTHintKeys.keyExponent n) (Gd n))

theorem leaf_exact_subexponential_of_dense_bound_profile_of
    (wp : PolyTPreparationRun.PreparationBudget) (D : DenseBody) (C : Nat) (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (hd : ExactSubexponentialTimeSpaceOnWith shape D (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase) :
    ExactSubexponentialTimeSpaceOnWith (leafCompositionShapeAt wp.polynomial.degree shape)
      (machine D) (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase := by
  obtain ⟨K,d,H,R,hH,hR,⟨htShape,hpShape⟩,hp⟩ := PolyTPreparationRun.preparation_exact_subexponential_profile_of wp
  obtain ⟨J,e,G,F,hG,hF,hshape,hq⟩ := hd
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  let P := fun n : Nat => K*(B n+2)^d
  let Q := fun n : Nat => J*(n+2)^e
  have hP : PB P := (PB.const K).mul ((hB.add (PB.const 2)).pow d)
  have hQ : PB Q := (PB.const J).mul ((PB.id'.add (PB.const 2)).pow e)
  have hA : PB (fun n => P n+Q n+n+2) := (((hP.add hQ).add PB.id').add (PB.const 2))
  obtain ⟨c,hc⟩ := hA
  have hmax : SublinearExponent (fun n => max (H n) (G n)) :=
    sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (sublinearExponent_add hH hG)
  have hmaxSpace : SublinearExponent (fun n => max (R n) (F n)) :=
    sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (sublinearExponent_add hR hF)
  refine ⟨c,c,fun n => max (H n) (G n),fun n => max (R n) (F n),
    hmax,hmaxSpace,⟨G,F,hshape,by rw [htShape],by rw [hpShape]⟩,?_⟩
  intro x hAdmitted
  obtain ⟨hv, hterminal⟩ := hAdmitted
  obtain ⟨T,S,hprep,hT,hS⟩ := hp (preparationInput x)
  obtain ⟨U,V,hdense,hU,hV⟩ := hq x ⟨hv, hterminal⟩
  change T ≤ K*(size (preparationInput x)+2)^d*2^(H x.1.length) at hT
  change S ≤ K*(size (preparationInput x)+2)^d*2^(R x.1.length) at hS
  let W := 2^(max (H x.1.length) (G x.1.length))
  let Z := 2^(max (R x.1.length) (F x.1.length))
  have hW1 : 1 ≤ W := Nat.two_pow_pos _
  have hZ1 : 1 ≤ Z := Nat.two_pow_pos _
  have hHW : 2^(H x.1.length) ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hHZ : 2^(R x.1.length) ≤ Z := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
  have hGW : 2^(G x.1.length) ≤ W := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  have hFZ : 2^(F x.1.length) ≤ Z := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
  have hp' : K*(size (preparationInput x)+2)^d ≤ P (size x) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hsize x) 2) _)
  have hT' := hT.trans (Nat.mul_le_mul hp' hHW)
  have hS' := hS.trans (Nat.mul_le_mul hp' hHZ)
  have hU' : U ≤ Q (size x)*W := hU.trans (Nat.mul_le_mul_left _ hGW)
  have hV' : V ≤ Q (size x)*Z := hV.trans (Nat.mul_le_mul_left _ hFZ)
  have hAW : (P (size x)+Q (size x)+size x+2)*W ≤ c*(size x+2)^c*W :=
    Nat.mul_le_mul_right _ ((hc (size x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have hAZ : (P (size x)+Q (size x)+size x+2)*Z ≤ c*(size x+2)^c*Z :=
    Nat.mul_le_mul_right _ ((hc (size x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have hWT := Nat.mul_le_mul_left (size x+2) hW1
  have hZS := Nat.mul_le_mul_left (size x+2) hZ1
  rw [Nat.mul_one] at hWT hZS
  have htime : T+1+U ≤ (P (size x)+Q (size x)+size x+2)*W := by
    rw [show P (size x)+Q (size x)+size x+2 = P (size x)+Q (size x)+(size x+2) by omega,
      Nat.add_mul,Nat.add_mul]
    omega
  have hspace : size x+max S V+1 ≤ (P (size x)+Q (size x)+size x+2)*Z := by
    rw [show P (size x)+Q (size x)+size x+2 = P (size x)+Q (size x)+(size x+2) by omega,
      Nat.add_mul,Nat.add_mul]
    have hh : max S V ≤ P (size x)*Z+Q (size x)*Z := max_le (by omega) (by omega)
    omega
  exact ⟨T+1+U,size x+max S V+1,leaf_returns_modelCount D x hv hprep hdense,
    htime.trans hAW,hspace.trans hAZ⟩

theorem leaf_exact_subexponential_of_dense_bound_profile
    (D : DenseBody) (C : Nat) (shape : (Nat → Nat) → (Nat → Nat) → Prop)
    (hd : ExactSubexponentialTimeSpaceOnWith shape D (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase) :
    ExactSubexponentialTimeSpaceOnWith (leafCompositionShape shape)
      (machine D) (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase := by
  obtain ⟨wp⟩ := PolyTPreparationRun.preparationBudget_nonempty
  obtain ⟨K,d,H,G,hH,hG,hs,hr⟩ :=
    leaf_exact_subexponential_of_dense_bound_profile_of wp D C shape hd
  exact ⟨K,d,H,G,hH,hG,⟨wp.polynomial.degree,hs⟩,hr⟩

theorem leaf_exact_subexponential_of_dense_bound_split
    (D : DenseBody) (C : Nat) (hd : ExactSubexponentialTimeSpaceOn D (AdmittedTerminal C) expected
      reducedLeafModelCount originalVariableCount leafInputBase) :
    ExactSubexponentialTimeSpaceOn (machine D) (AdmittedTerminal C) id leafModelCount
      originalVariableCount leafInputBase := by
  obtain ⟨J,e,G,F,hG,hF,hq⟩ := hd
  have hd' : ExactSubexponentialTimeSpaceOnWith (fun _ _ => True)
      D (AdmittedTerminal C) expected reducedLeafModelCount originalVariableCount leafInputBase :=
    ⟨J,e,G,F,hG,hF,True.intro,hq⟩
  obtain ⟨K,d,H,R,hH,hR,_,hr⟩ :=
    leaf_exact_subexponential_of_dense_bound_profile D C (fun _ _ => True) hd'
  exact ⟨K,d,H,R,hH,hR,hr⟩

#print axioms leaf_exact_subexponential_of_dense_bound_profile
#print axioms preparationInput_size
#print axioms leaf_exact_subexponential_of_dense_bound
#print axioms leaf_exact_subexponential_of_dense_bound_split
end GIR.Complexity.PolyTLeafRun
