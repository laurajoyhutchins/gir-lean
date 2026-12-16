import GIR.Complexity.Geography.PolyTScheduledWidth
import GIR.Complexity.Composition.PolyTWitnessDerived
import GIR.Complexity.Asymptotics.UniformGrowth
import GIR.Complexity.Representation.EncodedSize

/-! The actual public mask-key enumeration. The list of all GIR.RobustRetrieval.words is
not supplied as input or treated as polynomial in binary width. Each
width increment is one certified polynomial-time step, and the exact
size of every reachable intermediate state is bounded separately. -/
namespace GIR.Complexity.PolyTHintKeys
open Groundwork GIR.RobustRetrieval

abbrev Input := List Unit × Nat
abbrev State := Nat × List Unit × List Mask

def extend (xs : List Mask) : List Mask :=
  xs.map (false :: ·) ++ xs.map (true :: ·)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def extend_numbered : PolyTWitness extend := by
  unfold extend
  numbered_fun

theorem extend_poly : PolyT extend := extend_numbered.toPolyT

theorem weight_eq_count (s : Mask) : weight s = s.countP id := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp [weight,ih]
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weight_numbered : PolyTWitness weight := by
  exact (PolyTWitness.countP (f := fun (_ : Mask) b => b) (by numbered_fun) PolyTWitness.id').congr
    (fun s => (weight_eq_count s).symm)

theorem weight_poly : PolyT weight := weight_numbered.toPolyT

def selectKeys (p : Nat × List Mask) : List Mask := p.2.filter fun s => weight s ≤ p.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def selectKeys_numbered : PolyTWitness selectKeys := by
  unfold selectKeys
  exact PolyTWitness.filter (f := fun (p : Nat × List Mask) s => decide (weight s ≤ p.1))
    (PolyTWitness.decide_le (PolyTWitness.comp weight_numbered PolyTWitness.id'.snd) (by numbered_fun)) PolyTWitness.id'.snd

theorem selectKeys_poly : PolyT selectKeys := selectKeys_numbered.toPolyT

def init (p : Input) : State := (p.2,p.1,[[]])
def step (s : State) : State := (s.1,s.2.1.tail,extend s.2.2)
def out (s : State) : Option (List Mask) :=
  bif s.2.1.isEmpty then some (selectKeys (s.1,s.2.2)) else none

def machine : Stepped Input (List Mask) where
  σ := State
  init := init
  step := step
  out := out

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def step_numbered : PolyTWitness step := by
  unfold step
  exact PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.prodMk (by numbered_fun) (PolyTWitness.comp extend_numbered PolyTWitness.id'.snd.snd))

theorem step_poly : PolyT step := step_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def out_numbered : PolyTWitness out := by
  unfold out
  exact PolyTWitness.cond' (PolyTWitness.isEmpty (PolyTWitness.id'.snd.fst : PolyTWitness (fun s : State => s.2.1)))
    (PolyTWitness.some' (PolyTWitness.comp (g := fun s : State => (s.1,s.2.2)) selectKeys_numbered (by numbered_fun))) (PolyTWitness.const none)

theorem out_poly : PolyT out := out_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def machine_numbered : IsPolyTWitness machine where
  enc := inferInstanceAs (Enc State)
  carried := inferInstanceAs (Carried State)
  init := PolyTWitness.prodMk (PolyTWitness.snd PolyTWitness.id')
    (PolyTWitness.prodMk (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.const [[]]))
  step := step_numbered
  out := out_numbered

instance : IsPolyT machine := machine_numbered.toIsPolyT

theorem wordCount (j : Nat) : (GIR.RobustRetrieval.words j).length = 2^j :=
  GIR.RobustRetrieval.words_length j

/-- Exact size, in the compiler's existing carried-state measure. -/
theorem size_words (j : Nat) : size (GIR.RobustRetrieval.words j) = (2*j+2)*2^j+1 := by
  rw [size_list]
  have hm : (GIR.RobustRetrieval.words j).map (fun s => size s + 1) = (GIR.RobustRetrieval.words j).map (fun _ => 2*j+2) := by
    apply List.map_congr_left
    intro s hs
    rw [EncodedSize.size_mask,(mem_words j s).mp hs]
  rw [hm, show (fun _ : Mask => 2*j+2) = Function.const Mask (2*j+2) from rfl,
      List.map_const,List.sum_replicate,wordCount,nsmul_eq_mul,Nat.mul_comm]
  rfl

def stateBudget (d u : Nat) : Nat := d.size+1+(2*u+1)+((2*u+2)*2^u+1)

theorem state_le (d j : Nat) (w : List Unit) (u : Nat) (h : j+w.length ≤ u) :
    size ((d,w,GIR.RobustRetrieval.words j) : State) ≤ stateBudget d u := by
  have h₁ : j ≤ u := by omega
  have h₂ := Nat.mul_le_mul (show 2*j+2 ≤ 2*u+2 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)
  change size d + (size w + size (GIR.RobustRetrieval.words j)) ≤ stateBudget d u
  rw [size_nat,EncodedSize.size_units,size_words]
  unfold stateBudget
  omega

/-- The recursive proof follows the actual polynomial-time step and
charges every intermediate generated list, including the final list. -/
theorem reaches_keys (d j : Nat) (w : List Unit) (u : Nat) (h : j+w.length = u) :
    machine.Reaches (stateBudget d u) (hintKeys u d) (d,w,GIR.RobustRetrieval.words j) w.length := by
  induction w generalizing j with
  | nil =>
    apply Stepped.Reaches.halt
    · change (bif ([] : List Unit).isEmpty then some (selectKeys (d,GIR.RobustRetrieval.words j)) else none) = some (hintKeys u d)
      simp only [List.length_nil,Nat.add_zero] at h
      subst u
      rfl
    · exact state_le d j [] u (Nat.le_of_eq h)
  | cons a w ih =>
    apply Stepped.Reaches.step
    · rfl
    · exact state_le d j (a::w) u (Nat.le_of_eq h)
    · change machine.Reaches (stateBudget d u) (hintKeys u d) (d,w,GIR.RobustRetrieval.words (j+1)) w.length
      exact ih (j+1) (by simp at h; omega)

theorem runs_keys (w : List Unit) (d : Nat) :
    machine.Runs (w,d) w.length (stateBudget d w.length) (hintKeys w.length d) :=
  reaches_keys d 0 w w.length (Nat.zero_add _)

/-! Uniform size envelope for the concrete key-generation run. -/
open PolyTScheduledWidth

theorem width_bound (a : Ambient) : width a ≤ 10240*(scheduleScale a.length)^15 := by
  let s := scheduleScale a.length
  have hs : 1 ≤ s := (show 1 ≤ 3 by decide).trans (scheduleScale_ge a.length)
  let r := s^5
  have hr : 1 ≤ r := Nat.one_le_pow _ _ hs
  have hlog : (4*r).log2+1 ≤ 5*r := by
    have h := Nat.log2_le_self (4*r)
    omega
  calc
    width a ≤ 128*(4*r)^2*((4*r).log2+1) := by
      change 2*universalK (4*r) ≤ _
      calc
        _ ≤ 2*((4*r)*((4*r)*(32*((4*r).log2+1)))) :=
          Nat.mul_le_mul_left 2 (universalK_le_limit (4*r))
        _ ≤ _ := by
          rw [show 2*((4*r)*((4*r)*(32*((4*r).log2+1)))) =
            64*(4*r)^2*((4*r).log2+1) by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ 128*(4*r)^2*(5*r) := Nat.mul_le_mul_left _ hlog
    _ = 10240*s^15 := by unfold r; ring

theorem cutoff_le_width (a : Ambient) : cutoff a ≤ width a := by
  unfold cutoff universalD width
  have h : universalK (4*rate a) - (1*universalK (4*rate a)/(4*rate a)) - 1 ≤ universalK (4*rate a) :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  omega

theorem stateBudget_le_pow (d u : Nat) (hd : d ≤ u) : stateBudget d u ≤ 2^(2*u+4) := by
  have hu : u+1 ≤ 2^u := Nat.lt_two_pow_self
  have hds : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : (2*u+2)*2^u ≤ 2^(2*u+1) := by
    calc
      _ ≤ (2*2^u)*2^u := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [show 2*u+1 = u+u+1 by omega,pow_succ,pow_add]; ac_rfl
  have hb : 3*u+3 ≤ 2^(u+2) := by
    rw [pow_succ,pow_succ]
    omega
  have hb' := hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show u+2 ≤ 2*u+3 by omega))
  have hm' := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*u+1 ≤ 2*u+3 by omega))
  unfold stateBudget
  rw [pow_succ]
  omega

/-- Charge the width actually generated by the fixed schedule. -/
abbrev keyExponentAt (s : Nat) : Nat := 2*(2*universalK (4*s^5))+4

def keyExponent (n : Nat) : Nat := keyExponentAt (scheduleScale n)

theorem keyExponent_le_coarse (n : Nat) :
    keyExponent n ≤ 20484*(scheduleScale n)^15 := by
  have h := width_bound (List.replicate n ())
  change 2*universalK (4*(scheduleScale (List.replicate n ()).length)^5) ≤
    10240*(scheduleScale (List.replicate n ()).length)^15 at h
  simp only [List.length_replicate] at h
  have hp : 1 ≤ (scheduleScale n)^15 :=
    Nat.one_le_pow _ _ (by have := scheduleScale_ge n; omega)
  change 2*(2*universalK (4*(scheduleScale n)^5))+4 ≤ 20484*(scheduleScale n)^15
  omega

theorem keyExponent_sublinear : SublinearExponent keyExponent := by
  apply sublinearExponent_mono (g := fun n => 20484*(scheduleScale n)^15*((n+2).log2+1))
  · intro n
    exact (keyExponent_le_coarse n).trans (Nat.le_mul_of_pos_right _ (by omega))
  · exact logarithmic_support_sublinear 20484 15

/-- The actual key-generator's run satisfies one subexponential state and
step envelope at every original ambient dimension. Width construction
has its own PolyT certificate; it is not hidden in this run. -/
theorem scheduledKeys_runs_uniform (a : Ambient) :
    machine.Runs (widthList a,cutoff a) (2^(keyExponent a.length)) (2^(keyExponent a.length))
      (hintKeys (width a) (cutoff a)) := by
  have hw : (widthList a).length = width a := by simp [widthList]
  have hk : 2*width a+4 ≤ keyExponent a.length := le_rfl
  have ht : width a ≤ 2^(keyExponent a.length) :=
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := width a))).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := (stateBudget_le_pow (cutoff a) (width a) (cutoff_le_width a)).trans (Nat.pow_le_pow_right (by decide) hk)
  have hr := runs_keys (widthList a) (cutoff a)
  rw [hw] at hr
  exact hr.mono ht hs

#print axioms width_bound
#print axioms cutoff_le_width
#print axioms stateBudget_le_pow
#print axioms keyExponent_le_coarse
#print axioms keyExponent_sublinear
#print axioms scheduledKeys_runs_uniform
#print axioms extend_poly
#print axioms weight_poly
#print axioms selectKeys_poly
#print axioms step_poly
#print axioms out_poly
#print axioms wordCount
#print axioms size_words
#print axioms runs_keys
end GIR.Complexity.PolyTHintKeys
