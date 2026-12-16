import GIR.Complexity.Composition.NumberedMachine

/-! Optimize the split resource envelope from the inherited numbered
machine. The selector is a candidate; it does not yet replace the
schedule used by the compiled counter. -/
namespace GIR.Complexity.PolyTResourceOptimizer
open PolyTDenseTraversal

/-- Projection of the existing independent polynomial degrees. The
generic optimizer may also be tested with supplied numerical weights. -/
structure ResourceWeights where
  preparationSpaceDegree : Nat
  preparationDimensionDegree : Nat
  denseSpaceDegree : Nat
  compilerOverheadDegree : Nat

def timeExponentAt (w : ResourceWeights) (n s : Nat) : Nat :=
  sparseVisitExponentAt n s +
    max (PolyTHintKeys.keyExponentAt s)
      (preparedTimeDegree*dimensionExponentAt PolyTDFS.terminalDensityCoefficient
        w.preparationDimensionDegree n s)

def spaceExponentAt (w : ResourceWeights) (n s : Nat) : Nat :=
  max (w.preparationSpaceDegree*PolyTHintKeys.keyExponentAt s)
    (w.denseSpaceDegree*dimensionExponentAt PolyTDFS.terminalDensityCoefficient
      w.preparationDimensionDegree n s)

def compiledExponentAt (w : ResourceWeights) (n s : Nat) : Nat :=
  timeExponentAt w n s + w.compilerOverheadDegree*spaceExponentAt w n s

/-- These projections use #340's concrete producer and host witnesses.
There is no separate resource proof or choice-based extraction. -/
def concreteResourceWeights : ResourceWeights :=
  ⟨PolyTPreparationRun.concretePreparationBudgetWitness.degree,
    (concreteScheduledDimensionsWitness PolyTDFS.terminalDensityCoefficient).degree,
    ConstructiveHost.concretePreparedStorageWitness.degree,
    ConstructiveHost.concreteHostWitness.overheadPolynomial.degree⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem concrete_timeExponent_shape (n : Nat) :
    timeExponentAt concreteResourceWeights n (scheduleScale n) =
      ConstructiveHost.concreteWordCounterWitness.timeExponent n := by
  rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem concrete_spaceExponent_shape (n : Nat) :
    spaceExponentAt concreteResourceWeights n (scheduleScale n) =
      ConstructiveHost.concreteWordCounterWitness.spaceExponent n := by
  rfl

theorem concrete_exponent_shape (n : Nat) :
    compiledExponentAt concreteResourceWeights n (scheduleScale n) =
      ConstructiveHost.concreteCompiledTimeExponent n := by
  unfold compiledExponentAt ConstructiveHost.concreteCompiledTimeExponent
  rw [concrete_timeExponent_shape,concrete_spaceExponent_shape]
  rfl

/-- Primary objective: compiled time exponent. Secondary: live typed
workspace exponent. The polynomial input factor is not part of this key. -/
def resourceKey (w : ResourceWeights) (n s : Nat) : Nat × Nat :=
  (compiledExponentAt w n s,spaceExponentAt w n s)

def ResourceLE (a b : Nat × Nat) : Prop :=
  a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2)

instance (a b : Nat × Nat) : Decidable (ResourceLE a b) :=
  inferInstanceAs (Decidable (a.1 ≤ b.1 ∧ (a.1 = b.1 → a.2 ≤ b.2)))

theorem resourceLE_refl (a : Nat × Nat) : ResourceLE a a :=
  ⟨le_rfl,fun _ => le_rfl⟩

theorem resourceLE_trans {a b c : Nat × Nat}
    (hab : ResourceLE a b) (hbc : ResourceLE b c) : ResourceLE a c := by
  refine ⟨hab.1.trans hbc.1,?_⟩
  intro he
  have hab' : a.1 = b.1 := by have := hab.1; have := hbc.1; omega
  have hbc' : b.1 = c.1 := by have := hab.1; have := hbc.1; omega
  exact (hab.2 hab').trans (hbc.2 hbc')

theorem resourceLE_total (a b : Nat × Nat) : ResourceLE a b ∨ ResourceLE b a := by
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl ⟨Nat.le_of_lt h,fun he => (Nat.ne_of_lt h he).elim⟩
  · rcases Nat.le_total a.2 b.2 with h' | h'
    · exact Or.inl ⟨Nat.le_of_eq h,fun _ => h'⟩
    · exact Or.inr ⟨Nat.le_of_eq h.symm,fun _ => h'⟩
  · exact Or.inr ⟨Nat.le_of_lt h,fun he => (Nat.ne_of_lt h he).elim⟩

/-- Generic finite lexicographic minimization. There is no monotonicity
assumption on the objective, which has competing resource terms. -/
def resourceStep (score : Nat → Nat × Nat) (lo hi best s : Nat) : Nat :=
  if lo ≤ s ∧ s ≤ hi ∧ ResourceLE (score s) (score best) then s else best

theorem resourceStep_spec (score : Nat → Nat × Nat) (lo hi best s : Nat)
    (hbest : lo ≤ best ∧ best ≤ hi) :
    let out := resourceStep score lo hi best s
    lo ≤ out ∧ out ≤ hi ∧ ResourceLE (score out) (score best) ∧
      (lo ≤ s → s ≤ hi → ResourceLE (score out) (score s)) := by
  unfold resourceStep
  split
  · rename_i h
    exact ⟨h.1,h.2.1,h.2.2,fun _ _ => resourceLE_refl _⟩
  · rename_i h
    refine ⟨hbest.1,hbest.2,resourceLE_refl _,?_⟩
    intro hlo hhi
    rcases resourceLE_total (score s) (score best) with h' | h'
    · exact (h ⟨hlo,hhi,h'⟩).elim
    · exact h'

theorem resourceFold_spec (score : Nat → Nat × Nat) (lo hi : Nat)
    (xs : List Nat) (best : Nat) (hbest : lo ≤ best ∧ best ≤ hi) :
    let out := xs.foldl (resourceStep score lo hi) best
    lo ≤ out ∧ out ≤ hi ∧ ResourceLE (score out) (score best) ∧
      ∀ s ∈ xs, lo ≤ s → s ≤ hi → ResourceLE (score out) (score s) := by
  induction xs generalizing best with
  | nil => exact ⟨hbest.1,hbest.2,resourceLE_refl _,by simp⟩
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨hlo,hhi,hkey,hx⟩ := resourceStep_spec score lo hi best x hbest
    obtain ⟨hlo',hhi',hkey',hall⟩ := ih (resourceStep score lo hi best x) ⟨hlo,hhi⟩
    refine ⟨hlo',hhi',resourceLE_trans hkey' hkey,?_⟩
    intro s hs hsl hsh
    rcases List.mem_cons.mp hs with rfl | hs
    · exact resourceLE_trans hkey' (hx hsl hsh)
    · exact hall s hs hsl hsh

/-- Search precisely the scales bounded by the incumbent feasible maximum.
No resource score is evaluated in the singleton minimum-scale case. -/
def resourceOptimalScale (w : ResourceWeights) (n : Nat) : Nat :=
  let hi := scheduleScale n
  if hi ≤ 3 then hi
  else (List.range (hi+1)).foldl (resourceStep (resourceKey w n) 3 hi) hi

theorem resourceOptimalScale_spec (w : ResourceWeights) (n : Nat) :
    3 ≤ resourceOptimalScale w n ∧
    resourceOptimalScale w n ≤ scheduleScale n ∧
    ∀ s, 3 ≤ s → s ≤ scheduleScale n →
      ResourceLE (resourceKey w n (resourceOptimalScale w n)) (resourceKey w n s) := by
  unfold resourceOptimalScale
  split
  · rename_i h
    refine ⟨scheduleScale_ge n,le_rfl,?_⟩
    intro s hs ht
    have he : s = scheduleScale n := by omega
    rw [he]
    exact resourceLE_refl _
  · obtain ⟨hlo,hhi,_,hall⟩ := resourceFold_spec (resourceKey w n)
      3 (scheduleScale n) (List.range (scheduleScale n+1)) (scheduleScale n)
      ⟨scheduleScale_ge n,le_rfl⟩
    exact ⟨hlo,hhi,fun s hs ht => hall s (List.mem_range.mpr (by omega)) hs ht⟩

theorem resourceOptimalScale_admissible (w : ResourceWeights) (n : Nat)
    (h : 2*placementSlackExponent 3 ≤ (n+2).log2) :
    jointParameterFits n (resourceOptimalScale w n)
      (GIR.RobustRetrieval.retrievalGap (4*(resourceOptimalScale w n)^5)) := by
  obtain ⟨hlo,hhi,_⟩ := resourceOptimalScale_spec w n
  exact ⟨hlo,GIR.RobustRetrieval.retrievalGap_pos _,
    GIR.RobustRetrieval.retrievalGap_admissible _,
    (Nat.mul_le_mul_left 2 (placementSlackExponent_mono hhi)).trans
      (scheduleScale_admissible n h)⟩

/-- Global optimality over all jointly feasible scales in the ambient range,
each with its canonical minimum retrieval width. -/
theorem resourceOptimalScale_global (w : ResourceWeights) (n s m : Nat)
    (hs : s ≤ (n+2).log2) (h : jointParameterFits n s m) :
    ResourceLE (resourceKey w n (resourceOptimalScale w n)) (resourceKey w n s) :=
  (resourceOptimalScale_spec w n).2.2 s h.1 (scheduled_joint_maximal n s m hs h)

theorem resourceOptimalScale_no_worse (w : ResourceWeights) (n : Nat) :
    compiledExponentAt w n (resourceOptimalScale w n) ≤
      compiledExponentAt w n (scheduleScale n) :=
  ((resourceOptimalScale_spec w n).2.2 _ (scheduleScale_ge n) le_rfl).1

private theorem sublinear_max {f g : Nat → Nat}
    (hf : SublinearExponent f) (hg : SublinearExponent g) :
    SublinearExponent (fun n => max (f n) (g n)) :=
  sublinearExponent_mono (fun n => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    (sublinearExponent_add hf hg)

/-- Every fixed witness tuple has a sublinear incumbent exponent. The
candidate optimum inherits that bound without an asymptotic search oracle. -/
theorem compiledExponent_incumbent_sublinear (w : ResourceWeights) :
    SublinearExponent (fun n => compiledExponentAt w n (scheduleScale n)) := by
  have hQ := PolyTHintKeys.keyExponent_sublinear
  have hD := dimensionExponent_sublinear PolyTDFS.terminalDensityCoefficient
    w.preparationDimensionDegree
  exact sublinearExponent_add
    (sublinearExponent_add sparseVisitExponent_sublinear
      (sublinear_max hQ (sublinearExponent_mul preparedTimeDegree hD)))
    (sublinearExponent_mul w.compilerOverheadDegree
      (sublinear_max (sublinearExponent_mul w.preparationSpaceDegree hQ)
        (sublinearExponent_mul w.denseSpaceDegree hD)))

theorem optimizedExponent_sublinear (w : ResourceWeights) :
    SublinearExponent (fun n => compiledExponentAt w n (resourceOptimalScale w n)) :=
  sublinearExponent_mono (resourceOptimalScale_no_worse w)
    (compiledExponent_incumbent_sublinear w)

/-- Candidate choice for the actual concrete resource degrees. -/
def concreteOptimalScale (n : Nat) : Nat :=
  resourceOptimalScale concreteResourceWeights n

theorem concreteOptimalScale_no_worse (n : Nat) :
    compiledExponentAt concreteResourceWeights n (concreteOptimalScale n) ≤
      ConstructiveHost.concreteCompiledTimeExponent n := by
  rw [← concrete_exponent_shape]
  exact resourceOptimalScale_no_worse concreteResourceWeights n

#print axioms concrete_exponent_shape
#print axioms resourceOptimalScale_global
#print axioms resourceOptimalScale_admissible
#print axioms optimizedExponent_sublinear
end GIR.Complexity.PolyTResourceOptimizer
