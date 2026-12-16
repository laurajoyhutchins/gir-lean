import GIR.Complexity.Asymptotics.UniformResources
import GIR.Complexity.Geography.PolyTPreparationRun
import GIR.Complexity.Representation.EncodedSize
import GIR.Complexity.Asymptotics.PolynomialEnvelope

namespace GIR.Complexity.PolyTPreparationRun
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTPlacementArithmetic PolyTScheduledWidth
set_option maxHeartbeats 250000
theorem parameters_poly : PolyT parameters := by
  unfold parameters
  exact PolyT.prodMk (PolyT.comp rate_unary.poly PolyT.id'.fst)
    (PolyT.prodMk (PolyT.comp widthList_poly PolyT.id'.fst)
      (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.comp cutoff_poly PolyT.id'.fst))))

theorem threshold_poly : PolyT threshold := by
  have hK : PolyT (fun p : Params => p.1 ^ p.2.1.length) :=
    PolyT.pow_unary (by fun_prop) (Unary.of_length (by fun_prop : PolyT (fun p : Params => p.2.1)))
  have hB : PolyT (fun p : Params => binomFromWidth (p.2.1,p.2.1.length/2)) :=
    PolyT.comp binomFromWidth_poly (by fun_prop)
  exact PolyT.add (PolyT.add (PolyT.mul (PolyT.const 3) hK)
    (PolyT.mul (PolyT.mul (PolyT.const 3) (PolyT.pow_const hK 2))
      (PolyT.add (PolyT.add (PolyT.const 1) (PolyT.mul (PolyT.const 2) hK)) (PolyT.mul (PolyT.const 3) (PolyT.pow_const hK 2)))))
    (PolyT.mul (PolyT.pow_const hK 2) hB)

theorem isDirect_poly : PolyT isDirect := by
  unfold isDirect
  exact PolyT.decide_lt (by fun_prop) threshold_poly

theorem zeroAddress_poly : PolyT zeroAddress := by unfold zeroAddress; fun_prop

theorem directIncidences_poly : PolyT directIncidences := by
  have hz : PolyT (fun q : (Params × (List GIR.CNF.Literal × Nat)) × GIR.CNF.Literal => zeroAddress q.1.1) :=
    PolyT.comp zeroAddress_poly PolyT.id'.fst.fst
  have hmap : PolyT (fun q : Params × (List GIR.CNF.Literal × Nat) =>
      q.2.1.map fun l => (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData)) := by
    apply PolyT.map (f := fun (q : Params × (List GIR.CNF.Literal × Nat)) (l : GIR.CNF.Literal) =>
      (((q.2.2,l.1),0,[],l.2,[(l.1,1,zeroAddress q.1)]) : IncidenceData))
    · exact PolyT.prodMk (PolyT.prodMk (by fun_prop) (by fun_prop))
        (PolyT.prodMk (PolyT.const 0) (PolyT.prodMk (PolyT.const [])
          (PolyT.prodMk (by fun_prop) (PolyT.cons' (PolyT.prodMk (by fun_prop) (PolyT.prodMk (PolyT.const (1 : Int)) hz)) (PolyT.const [])))))
    · exact PolyT.id'.snd.fst
  unfold directIncidences
  exact PolyT.flatMap hmap (PolyT.comp zipIdx_poly (by fun_prop))

theorem directData_poly : PolyT directData := by
  have hv : PolyT (fun p : Params => p.2.2.1.map (fun _ => zeroAddress p)) :=
    PolyT.map (f := fun (p : Params) (_ : Unit) => zeroAddress p) (PolyT.comp zeroAddress_poly PolyT.id'.fst) (by fun_prop)
  have hp : PolyT (fun p : Params => p.2.2.2.1.map (fun _ => zeroAddress p)) :=
    PolyT.map (f := fun (p : Params) (_ : List GIR.CNF.Literal) => zeroAddress p) (PolyT.comp zeroAddress_poly PolyT.id'.fst) (by fun_prop)
  unfold directData
  exact PolyT.prodMk (PolyT.prodMk (PolyT.prodMk (by fun_prop)
    (PolyT.prodMk (by fun_prop) (PolyT.prodMk hv (PolyT.prodMk hp (PolyT.const [])))))
    (PolyT.prodMk (PolyT.const []) (PolyT.prodMk (PolyT.const [[]]) (PolyT.prodMk directIncidences_poly (PolyT.const 0))))) (PolyT.const 0)

theorem placement_poly : PolyT placement := by
  unfold placement
  exact PolyT.comp placementData_poly (by fun_prop)

theorem finish_poly : PolyT finish := by
  have hq : PolyT (fun p : Params × List Mask => placement p.1) := PolyT.comp placement_poly PolyT.id'.fst
  have hb := PolyT.comp copiesData_poly hq.snd.snd.snd.snd
  have hc : PolyT (fun p : Params × List Mask => incidencesData
      (((placement p.1).2.2.1,(placement p.1).2.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2),(placement p.1).2.2.2.2)) :=
    PolyT.comp incidencesData_poly (PolyT.prodMk (PolyT.prodMk hq.snd.snd.fst
      (PolyT.prodMk hq.snd.snd.snd.fst (by fun_prop))) hq.snd.snd.snd.snd)
  unfold finish
  dsimp only
  exact PolyT.prodMk (PolyT.prodMk hq (PolyT.prodMk PolyT.id'.snd (PolyT.prodMk hb (PolyT.prodMk hc (by fun_prop))))) (by fun_prop)

theorem begin_poly : PolyT begin := by
  have hk : PolyT (fun p : Params => PolyTHintKeys.init (p.2.1,p.2.2.2.2)) :=
    PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.const [[]]))
  exact PolyT.ite' (isDirect_poly.congr (fun p => by cases isDirect p <;> rfl))
    (PolyT.inr' directData_poly) (PolyT.inl' (PolyT.prodMk PolyT.id' hk))

abbrev Active := Params × PolyTHintKeys.State

theorem advance_poly : PolyT advance := by
  have ho : PolyT (fun p : Active => PolyTHintKeys.out p.2) := PolyT.comp PolyTHintKeys.out_poly PolyT.id'.snd
  have hn : PolyT (fun p : Active => (Sum.inl (p.1,PolyTHintKeys.step p.2) : State)) :=
    PolyT.inl' (PolyT.prodMk PolyT.id'.fst (PolyT.comp PolyTHintKeys.step_poly PolyT.id'.snd))
  have hf : PolyT (fun q : Active × List Mask => (Sum.inr (finish (q.1.1,q.2)) : State)) :=
    PolyT.inr' (PolyT.comp finish_poly (PolyT.prodMk PolyT.id'.fst.fst PolyT.id'.snd))
  have hl := PolyT.optionElim (f := fun (p : Active) (keys : List Mask) => (Sum.inr (finish (p.1,keys)) : State)) ho hn hf
  exact PolyT.sumCore hl (PolyT.inr' PolyT.id')

instance preparationIsPolyT : IsPolyT machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := by
    change PolyT (fun x : Input => begin (parameters x))
    exact PolyT.comp begin_poly parameters_poly
  step := advance_poly
  out := PolyT.sumCore (PolyT.const (none : Option Output) : PolyT (fun _ : Active => none)) (PolyT.some' PolyT.id')


private theorem size_filter_le {α : Type} [HasSize α] (p : α → Bool) (xs : List α) :
    size (xs.filter p) ≤ size xs := by
  rw [size_list,size_list]
  exact Nat.add_le_add_right ((List.filter_sublist (p := p) (l := xs)).map (fun a => size a+1) |>.sum_le_sum (fun _ _ => Nat.zero_le _)) 1

private theorem keys_size (a : Ambient) :
    size (hintKeys (width a) (cutoff a)) ≤ 2^(PolyTHintKeys.keyExponent a.length) := by
  have hb : 2*width a+4 ≤ PolyTHintKeys.keyExponent a.length := le_rfl
  have h := PolyTHintKeys.stateBudget_le_pow (cutoff a) (width a) (PolyTHintKeys.cutoff_le_width a)
  have h₁ : size (GIR.RobustRetrieval.words (width a)) ≤ PolyTHintKeys.stateBudget (cutoff a) (width a) := by
    rw [PolyTHintKeys.size_words]; unfold PolyTHintKeys.stateBudget; omega
  exact (size_filter_le _ _).trans (h₁.trans (h.trans (Nat.pow_le_pow_right (by decide) hb)))

/-- All materialized preparation data fit a fixed polynomial in the live input
and the uniform key allowance, shared by propositional and computational certificates. -/
def preparationBudgetEnvelope (P D F : Nat → Nat) (n : Nat) : Nat :=
  P n+n+1+D (P n)+F (P n+n)+1

def preparationBudgetWitness {P D F : Nat → Nat}
    (hP : PBWitness P) (hD : PBWitness D) (hF : PBWitness F) :
    PBWitness (preparationBudgetEnvelope P D F) :=
  (((((hP.add PBWitness.id').add (PBWitness.const 1)).add (hD.comp hP)).add
    (hF.comp (hP.add PBWitness.id'))).add (PBWitness.const 1))

private theorem preparationBudgetEnvelope_finish_le (P D F : Nat → Nat) (n : Nat) :
    F (P n+n)+1 ≤ preparationBudgetEnvelope P D F n := by
  unfold preparationBudgetEnvelope
  omega

theorem preparationBudget_bound (P D F : Nat → Nat)
    (mP : Monotone P) (mD : Monotone D) (mF : Monotone F)
    (bP : ∀ x : Input, size (parameters x) ≤ P (size x))
    (bD : ∀ p : Params, size (directData p) ≤ D (size p))
    (bF : ∀ p : Params × List Mask, size (finish p) ≤ F (size p)) :
    ∀ x : Input, budget x ≤ preparationBudgetEnvelope P D F
      (size x + 2^(PolyTHintKeys.keyExponent x.1.length)) := by
  intro x
  let n := size x+2^(PolyTHintKeys.keyExponent x.1.length)
  have hx : size x ≤ n := Nat.le_add_right _ _
  have hk : 2^(PolyTHintKeys.keyExponent x.1.length) ≤ n := Nat.le_add_left _ _
  have hp := (bP x).trans (mP hx)
  apply max_le
  · change size (parameters x)+2^(PolyTHintKeys.keyExponent x.1.length)+1 ≤ _
    change size (parameters x)+2^(PolyTHintKeys.keyExponent x.1.length)+1 ≤ P n+n+1+D (P n)+F (P n+n)+1
    omega
  · change size (expected x)+1 ≤ _
    let p := parameters x
    let k := universalK (4*rate x.1)
    have hw : p.2.1.length = 2*k := by
      simpa only [p,parameters,k] using widthList_length x.1
    by_cases hd : x.2.1.length < paddingThreshold (rate x.1) k
    · have he : directData p = expected x := by
        rw [directData_eq p k hw]
        unfold expected scheduledPrepared scheduledCap
        simp [hd,k,p,parameters]
      rw [← he]
      have hb := (bD p).trans (mD hp)
      change size (directData p)+1 ≤ P n+n+1+D (P n)+F (P n+n)+1
      omega
    · have he : finish (p,hintKeys (width x.1) (cutoff x.1)) = expected x := by
        change finish (p,hintKeys (2*k) p.2.2.2.2) = _
        rw [finish_eq p k hw]
        unfold expected scheduledPrepared scheduledCap
        simp [hd,k,p,parameters,cutoff]
      rw [← he]
      have hkeys : size (hintKeys (width x.1) (cutoff x.1)) ≤ n :=
        (keys_size x.1).trans hk
      have hp' : size p ≤ P n := hp
      have hs : size (p,hintKeys (width x.1) (cutoff x.1)) ≤ P n+n := by
        rw [size_prod]
        exact Nat.add_le_add hp' hkeys
      have hb : size (finish (p,hintKeys (width x.1) (cutoff x.1))) ≤ F (P n+n) :=
        (bF (p,hintKeys (width x.1) (cutoff x.1))).trans (mF hs)
      exact (Nat.add_le_add_right hb 1).trans
        (preparationBudgetEnvelope_finish_le P D F n)

theorem preparationBudget_polynomial : ∃ B : Nat → Nat, PB B ∧ ∀ x : Input,
    budget x ≤ B (size x + 2^(PolyTHintKeys.keyExponent x.1.length)) := by
  obtain ⟨P,hP,mP,bP⟩ := EncodedSize.poly_size_bound parameters_poly
  obtain ⟨D,hD,mD,bD⟩ := EncodedSize.poly_size_bound directData_poly
  obtain ⟨F,hF,mF,bF⟩ := EncodedSize.poly_size_bound finish_poly
  refine ⟨preparationBudgetEnvelope P D F,?_,preparationBudget_bound P D F mP mD mF bP bD bF⟩
  exact (((((hP.add PB.id').add (PB.const 1)).add (hD.comp hP)).add
    (hF.comp (hP.add PB.id'))).add (PB.const 1))

set_option maxHeartbeats 1000000 in
/-- Uniform subexponential preparation bound in the original ambient dimension,
polynomial in the explicit input size, from a supplied data-valued polynomial.
The coefficient and degree remain distinct, and the exact step exponent is
separate from the output-derived workspace exponent. -/
def preparationTimeSpaceWitness (B : Nat → Nat) (w : PBWitness B)
    (hb : ∀ x : Input, budget x ≤ B (size x + 2^(PolyTHintKeys.keyExponent x.1.length))) :
    UniformTimeSpaceWitness (fun time space =>
      ∀ x : Input, ∃ T S : Nat, machine.Runs x T S (expected x) ∧
        T ≤ time (originalVariableCount x) (size x + 2) ∧
        S ≤ space (originalVariableCount x) (size x + 2)) := by
  let c := w.degree
  let a := w.scale
  let K := max 2 a
  refine ⟨K,c,PolyTHintKeys.keyExponent,fun n => c*PolyTHintKeys.keyExponent n,
    PolyTHintKeys.keyExponent_sublinear,
    sublinearExponent_mul c PolyTHintKeys.keyExponent_sublinear,?_⟩
  intro x
  let E := PolyTHintKeys.keyExponent x.1.length
  have hp : 1 ≤ (size x+2)^c := Nat.one_le_pow _ _ (by omega)
  have hK : 2 ≤ K := Nat.le_max_left _ _
  have hT : 2^E+1 ≤ K*(size x+2)^c*2^E := by
    have hpow := Nat.two_pow_pos E
    have hmul := Nat.mul_le_mul hK hp
    rw [Nat.mul_one] at hmul
    exact (show 2^E+1 ≤ 2*2^E by omega).trans (Nat.mul_le_mul_right _ hmul)
  have hS : budget x ≤ K*(size x+2)^c*2^(c*E) :=
    ((hb x).trans ((w.le_separate (size x+2^E)).trans
      (polynomial_exponential_sum a c (size x) E))).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
  exact ⟨_,_,preparation_runs x,hT,hS⟩

/-- Compatibility for consumers needing one shared exponent. -/
def preparationUniformWitness (B : Nat → Nat) (w : PBWitness B)
    (hb : ∀ x : Input, budget x ≤ B (size x + 2^(PolyTHintKeys.keyExponent x.1.length))) :
    UniformResourceWitness (fun bound =>
      ∀ x : Input, RunsWithin machine x (expected x)
        (bound (originalVariableCount x) (size x + 2))) := by
  let v := preparationTimeSpaceWitness B w hb
  refine ⟨v.coefficient,v.degree,fun n => max (v.timeExponent n) (v.spaceExponent n),
    sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      (sublinearExponent_add v.timeSublinear v.spaceSublinear),?_⟩
  intro x
  obtain ⟨T,S,hr,hT,hS⟩ := v.sound x
  exact ⟨T,S,hr,
    hT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))),
    hS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)))⟩

theorem preparation_exact_subexponential :
    UniformSubexponentialResources fun bound =>
      ∀ x : Input, RunsWithin machine x (expected x)
        (bound (originalVariableCount x) (size x + 2)) := by
  obtain ⟨B,hB,hb⟩ := preparationBudget_polynomial
  obtain ⟨c,hc⟩ := hB
  exact (preparationUniformWitness B ⟨fun _ => (c,c),hc⟩ hb).toUniform

#print axioms advance_poly
#print axioms preparationIsPolyT
#print axioms preparation_exact_subexponential
end GIR.Complexity.PolyTPreparationRun
