import GIR.Complexity.Asymptotics.UniformResources
import GIR.Complexity.Geography.PolyTPreparationRun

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
      (PolyT.add (PolyT.add (PolyT.add (PolyT.const 1) hK) (PolyT.pow_const hK 2)) (PolyT.pow_const hK 3))))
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


/- Both `size` and `len` use the compiler's fixed encodings. The reverse
comparison is needed here to turn a compiler output-size bound into an
all-prefix state bound for the actual prepared result. -/
private class SizeLELen (α : Type) [HasSize α] [Enc α] : Prop where
  le : ∀ x : α, size x ≤ len x

private instance : SizeLELen Nat := ⟨fun x => by rw [size_nat,len_nat]; omega⟩
private instance : SizeLELen Int := ⟨fun x => by rw [size_int,len_int]; omega⟩
private instance : SizeLELen Bool := ⟨fun x => by rw [size_bool,len_bool]⟩
private instance : SizeLELen Unit := ⟨fun x => by rw [size_unit,len_unit]; decide⟩
private instance {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [SizeLELen α] [SizeLELen β] : SizeLELen (α × β) := ⟨fun x => by
  have h₁ := SizeLELen.le x.1
  have h₂ := SizeLELen.le x.2
  rw [size_prod,len_pair]; omega⟩
private instance {α : Type} [HasSize α] [Enc α] [SizeLELen α] : SizeLELen (List α) := ⟨fun xs => by
  induction xs with
  | nil => simp [size_list,len_list]
  | cons a xs ih =>
    have h := SizeLELen.le a
    rw [size_list,len_list] at ih
    rw [size_list,len_cons,List.map_cons,List.sum_cons]
    rw [len_list]
    omega⟩

private theorem size_bound {α β : Type} [HasSize α] [HasSize β] [Enc α] [Enc β]
    [Carried α] [SizeLELen β] {f : α → β} (h : PolyT f) :
    ∃ B : Nat → Nat, PB B ∧ Monotone B ∧ ∀ a, size (f a) ≤ B (size a) := by
  obtain ⟨t,ht,hm,hb⟩ := PolyT.len_bound h
  refine ⟨fun n => t (7*n), ht.comp ((PB.const 7).mul PB.id'), fun a b hab => hm (Nat.mul_le_mul_left _ hab),?_⟩
  intro a
  have hc := Carried.le a
  exact (SizeLELen.le (f a)).trans ((hb a).trans (hm (by omega)))

private theorem size_filter_le {α : Type} [HasSize α] (p : α → Bool) (xs : List α) :
    size (xs.filter p) ≤ size xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a with
    | false =>
      have h' : (a::xs).filter p = xs.filter p := by simp [h]
      rw [h']
      exact ih.trans (by rw [size_list,size_list,List.map_cons,List.sum_cons]; omega)
    | true =>
      have h' : (a::xs).filter p = a::xs.filter p := by simp [h]
      rw [h']
      simp only [size_list,List.map_cons,List.sum_cons] at ih ⊢
      omega

private theorem keys_size (a : Ambient) :
    size (hintKeys (width a) (cutoff a)) ≤ 2^(PolyTHintKeys.keyExponent a.length) := by
  have hw := PolyTHintKeys.width_bound a
  have hb : 2*width a+4 ≤ PolyTHintKeys.keyExponent a.length := by
    have hp : 1 ≤ (scheduleScale a.length)^15 := Nat.one_le_pow _ _ (by have := scheduleScale_ge a.length; omega)
    unfold PolyTHintKeys.keyExponent; omega
  have h := PolyTHintKeys.stateBudget_le_pow (cutoff a) (width a) (PolyTHintKeys.cutoff_le_width a)
  have h₁ : size (GIR.RobustRetrieval.words (width a)) ≤ PolyTHintKeys.stateBudget (cutoff a) (width a) := by
    rw [PolyTHintKeys.size_words]; unfold PolyTHintKeys.stateBudget; omega
  exact (size_filter_le _ _).trans (h₁.trans (h.trans (Nat.pow_le_pow_right (by decide) hb)))

/-- All materialized preparation data, including the result state, fit a
fixed polynomial in the live input and the uniform key allowance. -/
theorem preparationBudget_polynomial : ∃ B : Nat → Nat, PB B ∧ ∀ x : Input,
    budget x ≤ B (size x + 2^(PolyTHintKeys.keyExponent x.1.length)) := by
  obtain ⟨P,hP,mP,bP⟩ := size_bound parameters_poly
  obtain ⟨D,hD,mD,bD⟩ := size_bound directData_poly
  obtain ⟨F,hF,mF,bF⟩ := size_bound finish_poly
  let A := fun n : Nat => P n+n+1
  have hA : PB A := (hP.add PB.id').add (PB.const 1)
  refine ⟨fun n => A n+D (P n)+F (P n+n)+1,
    ((hA.add (hD.comp hP)).add (hF.comp (hP.add PB.id'))).add (PB.const 1),?_⟩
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
    have hw : p.2.1.length = 2*k := widthList_length x.1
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
      have hs : size (p,hintKeys (width x.1) (cutoff x.1)) ≤ P n+n := by
        rw [size_prod]
        change size p + size (hintKeys (width x.1) (cutoff x.1)) ≤ P n+n
        exact Nat.add_le_add hp ((keys_size x.1).trans hk)
      have hb := (bF _).trans (mF hs)
      change size (finish (p,hintKeys (width x.1) (cutoff x.1)))+1 ≤ P n+n+1+D (P n)+F (P n+n)+1
      omega

/-- Preparation itself has a single uniform subexponential state/step
bound in the original ambient dimension, polynomial in the explicit input
size. No schedule-dependent compiler or polynomial degree is selected. -/
theorem preparation_exact_subexponential :
    UniformSubexponentialResources fun bound =>
      ∀ x : Input,
        RunsWithin machine x (expected x)
          (bound (originalVariableCount x) (size x + 2)) := by
  obtain ⟨B,hB,hb⟩ := preparationBudget_polynomial
  obtain ⟨c,hc⟩ := hB
  let d := c+1
  let H := fun n => d*PolyTHintKeys.keyExponent n
  refine ⟨c+2,d,H,sublinearExponent_mul d PolyTHintKeys.keyExponent_sublinear,?_⟩
  intro x
  let E := PolyTHintKeys.keyExponent x.1.length
  let X := size x+2
  have he : 1 ≤ 2^E := Nat.one_le_pow _ _ (by decide)
  have hx : 1 ≤ X^d := Nat.one_le_pow _ _ (by dsimp [X]; omega)
  have hpow : 2^E ≤ 2^(H x.1.length) := by
    apply Nat.pow_le_pow_right (by decide)
    change E ≤ (c+1)*E
    rw [Nat.add_mul,Nat.one_mul]; omega
  have hT : 2^E+1 ≤ (c+2)*X^d*2^(H x.1.length) := by
    have h₂ : 2 ≤ (c+2)*X^d := by
      have h := Nat.mul_le_mul (show 2 ≤ c+2 by omega) hx
      simpa using h
    have h := Nat.mul_le_mul h₂ hpow
    omega
  have hbase : size x+2^E+1 ≤ X*2^E := by
    have h := Nat.mul_le_mul_right (size x+1) he
    change size x+2^E+1 ≤ (size x+2)*2^E
    rw [show size x+2 = (size x+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_comm (size x+1) (2^E)]
    omega
  have hS : budget x ≤ (c+2)*X^d*2^(H x.1.length) := by
    calc
      _ ≤ B (size x+2^E) := hb x
      _ ≤ c*(size x+2^E+1)^c := hc _
      _ ≤ c*(X*2^E)^c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ ≤ (c+2)*(X*2^E)^d := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) (by dsimp [d]; omega))
      _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul]; unfold H; rw [Nat.mul_comm E d]; ac_rfl
  exact ⟨_,_,preparation_runs x,hT,hS⟩


#print axioms advance_poly
#print axioms preparationIsPolyT
#print axioms preparation_exact_subexponential
end GIR.Complexity.PolyTPreparationRun
