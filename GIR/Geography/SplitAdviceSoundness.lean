import GIR.Geography.SplitAdvice
import GIR.Geography.AdviceLocality

open GIR.Scheme

/-! Accepted split advice is necessarily canonical. The converse uses
both actual label coordinates, even if both are the same color. -/
namespace GIR.Geography
open GIR.RobustRetrieval

private theorem zipIdx_get_mem (xs : List α) (i start : Nat) (hi : i < xs.length) :
    (xs[i],start+i) ∈ xs.zipIdx start := by
  induction xs generalizing i start with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => simp [List.zipIdx_cons]
    | succ i =>
      have h := ih i (start+1) (by simpa using hi)
      simpa [List.zipIdx_cons, Nat.add_assoc, Nat.add_comm 1 i] using
        (List.mem_cons_of_mem (a,start) h)

/-- Two checks of a nonempty occupied block force the two decoded
entries. Both checks may be performed by the same cluster. -/
theorem checked_block_canonical (p : Prepared) (eta gamma : Hints)
    (axis : Nat) (x : Nat → Bool) (b : List Slot) (i : Nat)
    (hz : (b,i) ∈ p.blocks.zipIdx) (s : Slot) (hb : b.head? = some s)
    (hl : s.labels.1[axis]! < p.placement.g)
    (hr : s.labels.2[axis]! < p.placement.g)
    (hc : checksAll (preparedView p) eta gamma axis x = true) :
    eta[i]! = hintVector p.keys b x (fun _ => true) ∧
    gamma[i]! = hintVector p.keys b x (fun t => !t.mask[axis]!) := by
  change (List.range p.placement.g).all (fun color => localChecks p eta gamma axis color x) = true at hc
  have hleft := List.all_eq_true.mp hc _ (List.mem_range.mpr hl)
  have hright := List.all_eq_true.mp hc _ (List.mem_range.mpr hr)
  unfold localChecks at hleft hright
  have hleft' := List.all_eq_true.mp hleft (b,i) hz
  have hright' := List.all_eq_true.mp hright (b,i) hz
  simp only [hb] at hleft' hright'
  have hg : hintVector p.keys b x (fun t => !t.mask[axis]!) = gamma[i]! := by
    have h := (Bool.and_eq_true_iff.mp hleft').1
    simpa using h
  have he : List.zipWith (·+·) gamma[i]!
      (hintVector p.keys b x (fun t => t.mask[axis]!)) = eta[i]! := by
    have h := (Bool.and_eq_true_iff.mp hright').2
    simpa using h
  rw [← hg,hintVector_split] at he
  exact ⟨he.symm,hg.symm⟩

private theorem unpack_length (width count : Nat) (xs : List Int) :
    (unpack width count xs).length = count := by
  induction count generalizing xs with
  | zero => rfl
  | succ count ih => simp [unpack, ih]

/-- If every occupied block has a head and its labels are in range, all
accepted decoded advice is canonical. This theorem has no unproved
hypothesis about retrieval coefficients or checks. -/
theorem accepted_advice_canonical (p : Prepared) (axis : Nat)
    (x : Nat → Bool) (eta gamma : List Int)
    (hb : ∀ b ∈ p.blocks, ∃ s, b.head? = some s ∧
      s.labels.1[axis]! < p.placement.g ∧ s.labels.2[axis]! < p.placement.g)
    (hc : checksAll (preparedView p) ((preparedView p).unpack eta)
      ((preparedView p).unpack gamma) axis x = true) :
    (preparedView p).unpack eta = (preparedView p).advice x ∧
    (preparedView p).unpack gamma = partialAdvice p axis x := by
  have hentry (i : Nat) (hi : i < p.blocks.length) :
      (unpack p.keys.length p.blocks.length eta)[i]! = hintVector p.keys p.blocks[i] x (fun _ => true) ∧
      (unpack p.keys.length p.blocks.length gamma)[i]! = hintVector p.keys p.blocks[i] x
        (fun t => !t.mask[axis]!) := by
    obtain ⟨s,hs,hl,hr⟩ := hb p.blocks[i] (List.getElem_mem hi)
    have hz : (p.blocks[i],i) ∈ p.blocks.zipIdx := by
      simpa using zipIdx_get_mem p.blocks i 0 hi
    exact checked_block_canonical p _ _ axis x _ i hz s hs hl hr hc
  constructor
  · change unpack p.keys.length p.blocks.length eta =
      p.blocks.map (fun b => hintVector p.keys b x (fun _ => true))
    apply List.ext_getElem
    · simp [unpack_length]
    · intro i hi hj
      have hb' : i < p.blocks.length := by simpa using hj
      have h := (hentry i hb').1
      rw [getElem!_pos _ i hi] at h
      simpa using h
  · change unpack p.keys.length p.blocks.length gamma =
      p.blocks.map (fun b => hintVector p.keys b x (fun t => !t.mask[axis]!))
    apply List.ext_getElem
    · simp [unpack_length]
    · intro i hi hj
      have hb' : i < p.blocks.length := by simpa using hj
      have h := (hentry i hb').2
      rw [getElem!_pos _ i hi] at h
      simpa using h

theorem scheduled_accepted_advice_canonical (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (x : Nat → Bool) (axis : Nat)
    (ha : axis < (preparedView (scheduledPrepared a b g n f)).width)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (hga : gamma ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (hc : checksAll (preparedView (scheduledPrepared a b g n f))
      ((preparedView (scheduledPrepared a b g n f)).unpack eta)
      ((preparedView (scheduledPrepared a b g n f)).unpack gamma) axis x = true) :
    (preparedView (scheduledPrepared a b g n f)).unpack eta =
      (preparedView (scheduledPrepared a b g n f)).advice x ∧
    (preparedView (scheduledPrepared a b g n f)).unpack gamma =
      partialAdvice (scheduledPrepared a b g n f) axis x := by
  let k := universalK (4*b)
  let d := universalD a (4*b)
  let rows := f.map (List.map Prod.fst)
  by_cases hsmall : n < paddingThreshold g k
  · have hp : scheduledPrepared a b g n f = directPrepared g k n f := by
      simp [scheduledPrepared,k,hsmall]
    rw [hp] at he hga ⊢
    have h1 : eta = [] := by simpa [preparedView,direct_domains_empty,adviceVectors] using he
    have h2 : gamma = [] := by simpa [preparedView,direct_domains_empty,adviceVectors] using hga
    subst eta
    subst gamma
    exact ⟨rfl,rfl⟩
  · let q := place g k n rows
    have hp : scheduledPrepared a b g n f = prepare q d f := by
      simp [scheduledPrepared,k,d,q,rows,hsmall]
    rw [hp] at ha hc ⊢
    apply accepted_advice_canonical _ _ _ _ _ _ hc
    intro c hmem
    change c ∈ copies q at hmem
    have hn := copies_nonempty q c hmem
    cases c with
    | nil => exact False.elim (hn rfl)
    | cons s rest =>
      have hh := occupied_labels_bound g k n rows hg hv _ hmem s (by simp) axis ha
      exact ⟨s,rfl,hh.1,hh.2⟩

theorem acceptedAdvice_eq_actualAdvice (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ∀ x : Nat → Bool, ∀ axis < s.width,
      ∀ eta ∈ adviceVectors s.domains, ∀ gamma ∈ adviceVectors s.domains,
        checksAll s (s.unpack eta) (s.unpack gamma) axis x = true →
          s.unpack eta = s.advice x := by
  dsimp only
  intro x axis ha eta he gamma hg' hc
  exact (scheduled_accepted_advice_canonical a b g n f hg hv x axis ha eta gamma he hg' hc).1

theorem exists_unique_compatible_splitAdvice (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true) :
    let s := preparedView (scheduledPrepared a b g n f)
    ∀ x : Nat → Bool, ∀ axis < s.width,
      ∀ eta ∈ adviceVectors s.domains, s.unpack eta = s.advice x →
      ∃ gamma ∈ adviceVectors s.domains,
        checksAll s (s.unpack eta) (s.unpack gamma) axis x = true ∧
        ∀ other ∈ adviceVectors s.domains,
          checksAll s (s.unpack eta) (s.unpack other) axis x = true → other = gamma := by
  dsimp only
  let p := scheduledPrepared a b g n f
  intro x axis ha eta he had
  obtain ⟨gamma,hga,hc⟩ := concrete_split_exists p axis x eta had
  refine ⟨gamma,hga,hc,?_⟩
  intro other ho hcheck
  apply prepared_unpack_injective p other gamma ho hga
  exact (scheduled_accepted_advice_canonical a b g n f hg hv x axis ha eta other he ho hcheck).2.trans
    (scheduled_accepted_advice_canonical a b g n f hg hv x axis ha eta gamma he hga hc).2.symm

#print axioms checked_block_canonical
#print axioms accepted_advice_canonical
#print axioms scheduled_accepted_advice_canonical
#print axioms acceptedAdvice_eq_actualAdvice
#print axioms exists_unique_compatible_splitAdvice

end GIR.Geography
