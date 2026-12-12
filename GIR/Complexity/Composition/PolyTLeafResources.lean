import GIR.Complexity.Composition.PolyTLeafRun

/-! Uniform charge of the actual leaf wrapper. Once the dense body
supplies its resource witness, no extra preparation or multiplicity
resource premise remains. The uniform exponent is in the original n. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.SAT.Occurrence PolyTOccurrenceRun PolyTScheduledWidth
set_option maxHeartbeats 500000

private theorem pair_size_le_len {α β : Type} [Enc α] [Enc β] [HasSize α] [HasSize β]
    (a : α) (b : β) (ha : size a ≤ len a) (hb : size b ≤ len b) : size (a,b) ≤ len (a,b) := by
  rw [size_prod,len_pair]; dsimp only; omega

private theorem list_size_le_len {α : Type} [Enc α] [HasSize α]
    (h : ∀ a : α, size a ≤ len a) (xs : List α) : size xs ≤ len xs := by
  induction xs with
  | nil => simp [size_list,len_list]
  | cons a xs ih =>
    have ha := h a
    rw [size_list,len_list] at ih
    rw [size_list,len_cons,List.map_cons,List.sum_cons,len_list]
    omega

private theorem input_size_le_len (x : PolyTPreparationRun.Input) : size x ≤ len x := by
  have hunit (u : Unit) : size u ≤ len u := by cases u; decide
  have hl (a : Ambient) := list_size_le_len hunit a
  have hn (n : Nat) : size n ≤ len n := by rw [size_nat,len_nat]; omega
  have hb (b : Bool) : size b ≤ len b := by rw [size_bool,len_bool]
  have hp (l : GIR.CNF.Literal) := pair_size_le_len l.1 l.2 (hn l.1) (hb l.2)
  have hf := list_size_le_len (list_size_le_len hp) x.2.2
  exact pair_size_le_len x.1 x.2 (hl x.1) (pair_size_le_len x.2.1 x.2.2 (hl x.2.1) hf)

/-- Occurrence-copy input construction has a fixed polynomial size bound,
including every original and copied ambient variable. -/
theorem preparationInput_size : ∃ B : Nat → Nat, PB B ∧ ∀ x : Input, size (preparationInput x) ≤ B (size x) := by
  obtain ⟨t,ht,hm,hb⟩ := PolyT.len_bound preparationInput_poly
  refine ⟨fun n => t (7*n),ht.comp ((PB.const 7).mul PB.id'),?_⟩
  intro x
  have h := Carried.le x
  exact (input_size_le_len _).trans ((hb x).trans (hm (by omega)))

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
  refine ⟨T+1+U,size x+max S V+1,leaf_returns_modelCount D x hv hprep hdense,?_,?_⟩
  · apply Nat.le_trans _ hA'
    rw [show P (size x)+Q (size x)+size x+2 = P (size x)+Q (size x)+(size x+2) by omega, Nat.add_mul,Nat.add_mul]
    rw [Nat.mul_one] at hW
    omega
  · apply Nat.le_trans _ hA'
    rw [show P (size x)+Q (size x)+size x+2 = P (size x)+Q (size x)+(size x+2) by omega, Nat.add_mul,Nat.add_mul]
    rw [Nat.mul_one] at hW
    have hh : max S V ≤ P (size x)*W+Q (size x)*W := max_le (by omega) (by omega)
    omega

#print axioms preparationInput_size
#print axioms leaf_exact_subexponential_of_dense_bound
end GIR.Complexity.PolyTLeafRun
