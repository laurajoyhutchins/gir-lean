import GIR.Complexity.Representation.ScheduledBucketEnvelope

/-! Proof-only history of the actual nested signed fold. The history is not
materialized by the counting algorithm. It records the accumulator after
every physical polynomial term (even a skipped term), in reverse order.
The initial state is also recorded. -/
namespace GIR.Complexity.BucketPrefixes
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

structure History where
  current : SignedTotals
  visited : List SignedTotals

def initial (a : SignedTotals) : History := ⟨a,[a]⟩

def step (cap axis : Nat) (h : History) (t : Exponent × Int) : History :=
  let next := if owner cap t.1 == some axis then h.current.addInt t.2 else h.current
  ⟨next,next::h.visited⟩

def valid (h : History) (a : SignedTotals) : Prop :=
  h.current = a ∧ a ∈ h.visited ∧
    ∀ b ∈ h.visited, b.positive ≤ a.positive ∧ b.negative ≤ a.negative

private theorem initial_valid (a : SignedTotals) : valid (initial a) a := by
  simp [initial,valid]

private theorem addInt_mono (a : SignedTotals) (z : Int) :
    a.positive ≤ (a.addInt z).positive ∧ a.negative ≤ (a.addInt z).negative := by
  unfold SignedTotals.addInt SignedTotals.push
  split <;> simp

private theorem step_valid (cap axis : Nat) (h : History) (a : SignedTotals)
    (t : Exponent × Int) (hv : valid h a) :
    valid (step cap axis h t) (if owner cap t.1 == some axis then a.addInt t.2 else a) := by
  obtain ⟨ha,hm,hb⟩ := hv
  unfold step valid
  rw [ha]
  split
  · refine ⟨rfl,by simp,?_⟩
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · obtain ⟨hp,hn⟩ := hb b hmem
      obtain ⟨hp',hn'⟩ := addInt_mono a t.2
      exact ⟨Nat.le_trans hp hp',Nat.le_trans hn hn'⟩
  · refine ⟨rfl,by simp,?_⟩
    intro b hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · exact hb b hmem

/-- A relation preserved by one callback is preserved by the actual list
fold. The relation can simultaneously express projection and invariants. -/
private theorem foldl_rel (xs : List α) (f : β → α → β) (g : γ → α → γ)
    (R : β → γ → Prop) (x : β) (y : γ) (h : R x y)
    (hs : ∀ a b t, R a b → R (f a t) (g b t)) :
    R (xs.foldl f x) (xs.foldl g y) := by
  induction xs generalizing x y with
  | nil => exact h
  | cons t ts ih => exact ih _ _ (hs x y t h)

private theorem choices_rel (ds : List (List α)) (rev : List α)
    (f : List α → β → β) (g : List α → γ → γ)
    (R : β → γ → Prop) (x : β) (y : γ) (h : R x y)
    (hs : ∀ a b t, R a b → R (f t a) (g t b)) :
    R (foldChoices f ds rev x) (foldChoices g ds rev y) := by
  induction ds generalizing rev x y with
  | nil => exact hs x y rev.reverse h
  | cons dom rest ih =>
    simp only [foldChoices]
    exact foldl_rel dom _ _ R x y h (fun a b t hab => ih (t::rev) a b hab)

private theorem masks_rel (n cap : Nat) (rev : Mask)
    (f : Mask → β → β) (g : Mask → γ → γ)
    (R : β → γ → Prop) (x : β) (y : γ) (h : R x y)
    (hs : ∀ a b t, R a b → R (f t a) (g t b)) :
    R (foldMasks f n cap rev x) (foldMasks g n cap rev y) := by
  induction n generalizing cap rev x y with
  | zero => exact hs x y rev.reverse h
  | succ n ih =>
    by_cases hc : cap = 0
    · simpa [foldMasks,hc] using ih cap (false::rev) x y h
    · simpa [foldMasks,hc] using ih (cap-1) (true::rev) _ _ (ih cap (false::rev) x y h)

def contractHistory (s : Scheme I H) (cap axis : Nat) (eta gamma : H)
    (mask : Mask) (h : History) : History :=
  (contractPoly s eta gamma axis mask).foldl (step cap axis) h

theorem contractHistory_valid (s : Scheme I H) (cap axis : Nat) (eta gamma : H)
    (mask : Mask) (h : History) (a : SignedTotals) (hv : valid h a) :
    valid (contractHistory s cap axis eta gamma mask h) (contractTotals s cap axis eta gamma mask a) :=
  foldl_rel _ _ _ valid h a hv (fun h a t ht => step_valid cap axis h a t ht)

/-- Logging never removes an earlier recorded state. -/
theorem term_history_retains (cap axis : Nat) (p : Poly) (h : History)
    (z : SignedTotals) (hz : z ∈ h.visited) :
    z ∈ (p.foldl (step cap axis) h).visited := by
  induction p generalizing h with
  | nil => exact hz
  | cons t ts ih =>
    apply ih (step cap axis h t)
    exact List.mem_cons_of_mem _ hz

/-- Every truncation of the physical term fold is recorded, not just the
last update. This also covers empty and overlong prefixes. -/
theorem term_prefix_mem (cap axis : Nat) (p : Poly) (j : Nat) (h : History)
    (a : SignedTotals) (hv : valid h a) :
    ownedTotals cap axis (p.take j) a ∈ (p.foldl (step cap axis) h).visited := by
  have hpre : valid ((p.take j).foldl (step cap axis) h)
      (ownedTotals cap axis (p.take j) a) :=
    foldl_rel _ _ _ valid h a hv (fun h a t ht => step_valid cap axis h a t ht)
  have hm := term_history_retains cap axis (p.drop j)
    ((p.take j).foldl (step cap axis) h) _ hpre.2.1
  rw [← List.foldl_append, List.take_append_drop] at hm
  exact hm

/-- Same nested callbacks as countSchemeTotalsFrom; only the proof ghost
state differs. Each inner contraction runs the exact physical term fold. -/
def historyFrom (s : Scheme I H) (cap : Nat) (h : History) : History :=
  foldChoices (fun etaFlat total =>
    (List.range s.width).foldl (fun total axis =>
      foldChoices (fun gammaFlat total =>
        foldMasks (fun mask total =>
          contractHistory s cap axis (s.unpack etaFlat) (s.unpack gammaFlat) mask total)
          s.incidences.length cap [] total) s.domains [] total) total) s.domains [] h

theorem historyFrom_valid (s : Scheme I H) (cap : Nat) (h : History)
    (a : SignedTotals) (hv : valid h a) :
    valid (historyFrom s cap h) (countSchemeTotalsFrom s cap a) := by
  unfold historyFrom countSchemeTotalsFrom
  apply choices_rel _ _ _ _ valid _ _ hv
  intro x y eta hxy
  apply foldl_rel _ _ _ valid _ _ hxy
  intro x y axis hxy
  apply choices_rel _ _ _ _ valid _ _ hxy
  intro x y gamma hxy
  apply masks_rel _ _ _ _ _ valid _ _ hxy
  intro x y mask hxy
  exact contractHistory_valid _ _ _ _ _ _ _ _ hxy

def scheduledHistory (a b g n : Nat) (f : GIR.CNF.Formula) : History :=
  historyFrom (preparedView (scheduledPrepared a b g n f)) (scheduledCap a b g n) (initial ⟨0,0⟩)

theorem scheduledHistory_valid (a b g n : Nat) (f : GIR.CNF.Formula) :
    valid (scheduledHistory a b g n f) (scheduledTotals a b g n f) :=
  historyFrom_valid _ _ _ _ (initial_valid _)

/-- Every recorded coefficient boundary is componentwise bounded by the
final exact two-bucket state, regardless of cancellation or sign. -/
theorem scheduled_prefix_mass (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (z : SignedTotals) (hz : z ∈ (scheduledHistory a b g n f).visited) :
    totalMass z ≤ 2^(scheduledBucketExponent a b g n f) := by
  obtain ⟨hp,hq⟩ := (scheduledHistory_valid a b g n f).2.2 z hz
  have hm := scheduledTotals_exponent a b g n f hg hv
  unfold totalMass at *
  omega

theorem scheduled_prefix_width (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (z : SignedTotals) (hz : z ∈ (scheduledHistory a b g n f).visited) :
    upperExponent z.positive + upperExponent z.negative ≤
      2*(scheduledBucketExponent a b g n f+1) := by
  have hm := scheduled_prefix_mass a b g n f hg hv z hz
  unfold totalMass at hm
  have hp := upperExponent_le_of_le_pow z.positive (scheduledBucketExponent a b g n f) (by omega)
  have hq := upperExponent_le_of_le_pow z.negative (scheduledBucketExponent a b g n f) (by omega)
  omega

private theorem term_mass_le (p : Poly) (t : Exponent × Int) (ht : t ∈ p) :
    t.2.natAbs ≤ coefficientMass p := by
  induction p with
  | nil => simp at ht
  | cons u us ih =>
    rcases u with ⟨e,c⟩
    rcases List.mem_cons.mp ht with he | ht
    · subst t; simp [coefficientMass]
    · have h := ih ht
      simp only [coefficientMass]
      omega

/-- Every incoming term magnitude in a real scheduled contraction is
bounded before the ownership test, including skipped terms. -/
theorem scheduled_term_width (a b g n : Nat) (f : GIR.CNF.Formula)
    (hg : 2 ≤ g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared a b g n f)).domains)
    (axis : Nat) (mask : Mask) (t : Exponent × Int)
    (ht : let s := preparedView (scheduledPrepared a b g n f)
      t ∈ contractPoly s (s.unpack eta) (s.unpack gamma) axis mask) :
    upperExponent t.2.natAbs ≤ scheduledBucketExponent a b g n f+1 := by
  have hm := scheduled_contract_polynomial_mass a b g n f hg hv eta gamma he axis mask
  have hc := scheduled_contraction_exponent a b g n f
  have hterm := term_mass_le _ t ht
  have hpow : t.2.natAbs ≤ 2^(scheduledContractionExponent a b g n f) :=
    Nat.le_trans (Nat.le_trans hterm hm) hc
  have hb : scheduledContractionExponent a b g n f ≤ scheduledBucketExponent a b g n f := by
    unfold scheduledBucketExponent
    dsimp only
    omega
  have hw := upperExponent_le_of_le_pow _ _ hpow
  omega

/-- Uniform numerical allowance for the existing preloaded accumulator
callback. The trace premise is deliberately explicit: this theorem does
not assert that the candidate relocated callback has been verified. -/
theorem callback_allowance (B p q c T : Nat)
    (hm : p+q ≤ 2^B) (hc : c ≤ B+1)
    (ht : T ≤ 33*(max (max (upperExponent p) (upperExponent q)) c+1)+33) :
    T ≤ 33*B+99 := by
  have hp := upperExponent_le_of_le_pow p B (by omega)
  have hq := upperExponent_le_of_le_pow q B (by omega)
  have hmax := Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hp,hq⟩,hc⟩
  omega

example : ((([([0],(7 : Int)),([0],-7),([1],42)] : Poly).foldl (step 0 0) (initial ⟨0,0⟩))).visited =
    [⟨7,7⟩,⟨7,7⟩,⟨7,0⟩,⟨0,0⟩] := by decide
example : (([] : Poly).foldl (step 0 0) (initial ⟨3,5⟩)).visited = [⟨3,5⟩] := by decide

#print axioms contractHistory_valid
#print axioms term_history_retains
#print axioms term_prefix_mem
#print axioms historyFrom_valid
#print axioms scheduledHistory_valid
#print axioms scheduled_prefix_mass
#print axioms scheduled_prefix_width
#print axioms scheduled_term_width
#print axioms callback_allowance
end GIR.Complexity.BucketPrefixes
