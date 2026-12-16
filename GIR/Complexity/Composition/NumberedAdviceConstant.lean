import GIR.Complexity.Geography.PolyTAdviceConstant
import GIR.Complexity.Composition.NumberedWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTAdviceConstant
open Groundwork GIR.RobustRetrieval
open GIR.Geography
open NumberedPolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem delta (s u : Mask) (z : Int) :
    signedFold s (fun v => if v = u then z else 0) =
      if subset u s then (if weight u % 2 = 0 then z else -z) else 0 := by
  induction s generalizing u z with
  | nil => cases u <;> simp [signedFold, subset, weight]
  | cons b s ih =>
    cases u with
    | nil => cases b <;> simp [signedFold, subset, fold_zero]
    | cons a u =>
      cases b <;> cases a <;>
        simp only [signedFold, List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
          false_and, true_and, ite_false, fold_zero, subset, Bool.not_false,
          Bool.not_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and,
          weight, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add]
      all_goals rw [ih]
      all_goals split <;> simp_all
      all_goals split <;> simp_all <;> omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem lookup_sum (keys : List Mask) (values : List Int) (u : Mask)
    (hn : keys.Nodup) :
    lookup keys values u = ((keys.zip values).map (fun p => if u = p.1 then p.2 else 0)).sum := by
  induction keys generalizing values with
  | nil => rfl
  | cons k ks ih =>
    cases values with
    | nil => rfl
    | cons z zs =>
      have h := List.nodup_cons.mp hn
      by_cases he : k = u
      · subst u
        have hz : ((ks.zip zs).map (fun p => if k = p.1 then p.2 else 0)).sum = 0 := by
          have hmap : (ks.zip zs).map (fun p => if k = p.1 then p.2 else 0) =
              (ks.zip zs).map (fun _ => (0 : Int)) := by
            apply List.map_congr_left
            intro p hp
            have hk : p.1 ∈ ks := (List.of_mem_zip hp).1
            have hne : k ≠ p.1 := fun he => h.1 (he ▸ hk)
            simp [hne]
          rw [hmap]
          simp
        simp [lookup, hz]
      · simp [lookup, he, Ne.symm he, ih zs h.2]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem subset_zip (u s : Mask) : subset u s =
    (decide (u.length = s.length) && (u.zip s).all (fun p => !p.1 || p.2)) := by
  induction u generalizing s with
  | nil => cases s <;> simp [subset]
  | cons b u ih =>
    cases s with
    | nil => simp [subset]
    | cons c s =>
      rw [subset, ih]
      simp [Bool.and_left_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def subset_numbered : NumberedPolyTWitness (fun p : Mask × Mask => subset p.1 p.2) := by
  let hz : NumberedPolyTWitness (fun p : Mask × Mask => p.1.zip p.2) := NumberedPolyTWitness.zip NumberedPolyTWitness.id'.fst NumberedPolyTWitness.id'.snd
  let ha : NumberedPolyTWitness (fun p : Mask × Mask => (p.1.zip p.2).all (fun q => !q.1 || q.2)) :=
    NumberedPolyTWitness.all (f := fun (_ : Mask × Mask) (q : Bool × Bool) => !q.1 || q.2) (by numbered_fun) hz
  let hl : NumberedPolyTWitness (fun p : Mask × Mask => decide (p.1.length = p.2.length)) :=
    NumberedPolyTWitness.decide_eq (NumberedPolyTWitness.length NumberedPolyTWitness.id'.fst) (NumberedPolyTWitness.length NumberedPolyTWitness.id'.snd)
  exact (NumberedPolyTWitness.and' hl ha).congr (fun p => (subset_zip p.1 p.2).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem weight_count (u : Mask) : weight u = u.countP id := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [weight, ih, Nat.add_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weight_numbered : NumberedPolyTWitness (weight : Mask → Nat) := by
  let h : NumberedPolyTWitness (fun u : Mask => u.countP id) :=
    NumberedPolyTWitness.countP (f := fun (_ : Mask) (b : Bool) => b) NumberedPolyTWitness.id'.snd NumberedPolyTWitness.id'
  exact h.congr (fun u => (weight_count u).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem signed_sum_fold (xs : List Int) (a : Int) :
    xs.foldl (·+·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons z zs ih => simp [ih, Int.add_assoc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def signed_sum_numbered : NumberedPolyTWitness (fun xs : List Int => xs.sum) := by
  let h : NumberedPolyTWitness (fun xs : List Int => xs.foldl (·+·) (0 : Int)) := by
    refine NumberedPolyTWitness.foldlAddBound (g := fun (_ : List Int) a z => a+z) NumberedPolyTWitness.id'
      (NumberedPolyTWitness.const 0) (NumberedPolyTWitness.addZ NumberedPolyTWitness.id'.snd.fst NumberedPolyTWitness.id'.snd.snd) ⟨id, PBWitness.id', ?_⟩
    intro xs a z hz
    exact (GIR.AnthropicProbe.signedAdd_len a z).trans (Nat.add_le_add_left (len_le_of_mem hz) _)
  exact h.congr (fun xs => by rw [signed_sum_fold, Int.zero_add])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scan_numbered : NumberedPolyTWitness (fun p : Input => scan p.1 p.2.1 p.2.2) := by
  let Contribution := Input × (Mask × Int)
  let hs : NumberedPolyTWitness (fun q : Contribution => subset q.2.1 q.1.2.2) :=
    NumberedPolyTWitness.comp (g := fun q : Contribution => (q.2.1,q.1.2.2)) subset_numbered
      (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.snd.fst NumberedPolyTWitness.id'.fst.snd.snd)
  let hw : NumberedPolyTWitness (fun q : Contribution => weight q.2.1) :=
    NumberedPolyTWitness.comp (g := fun q : Contribution => q.2.1) weight_numbered NumberedPolyTWitness.id'.snd.fst
  let hp : NumberedPolyTWitness (fun q : Contribution => decide (weight q.2.1 % 2 = 0)) :=
    NumberedPolyTWitness.decide_eq (NumberedPolyTWitness.mod hw (NumberedPolyTWitness.const 2)) (NumberedPolyTWitness.const 0)
  let hsign : NumberedPolyTWitness (fun q : Contribution => if weight q.2.1 % 2 = 0 then q.2.2 else -q.2.2) :=
    (NumberedPolyTWitness.cond' hp NumberedPolyTWitness.id'.snd.snd (NumberedPolyTWitness.negZ NumberedPolyTWitness.id'.snd.snd)).congr (fun q => by split <;> simp_all)
  let hc : NumberedPolyTWitness (fun q : Contribution => if subset q.2.1 q.1.2.2 then
      (if weight q.2.1 % 2 = 0 then q.2.2 else -q.2.2) else 0) :=
    (NumberedPolyTWitness.cond' hs hsign (NumberedPolyTWitness.const 0)).congr (fun q => by cases subset q.2.1 q.1.2.2 <;> simp)
  let hm : NumberedPolyTWitness (fun p : Input => (p.1.zip p.2.1).map (fun q =>
      if subset q.1 p.2.2 then (if weight q.1 % 2 = 0 then q.2 else -q.2) else 0)) :=
    NumberedPolyTWitness.map hc (NumberedPolyTWitness.zip NumberedPolyTWitness.id'.fst NumberedPolyTWitness.id'.snd.fst)
  exact NumberedPolyTWitness.comp signed_sum_numbered hm

open GIR.Geography

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def callback_numbered : NumberedPolyTWitness callback := by
  let hv : NumberedPolyTWitness (fun x : CallbackInput => x.2.1.getD x.2.2.1 []) :=
    NumberedPolyTWitness.getD NumberedPolyTWitness.id'.snd.fst NumberedPolyTWitness.id'.snd.snd.fst (NumberedPolyTWitness.const [])
  exact NumberedPolyTWitness.comp (g := fun x : CallbackInput => (x.1, x.2.1.getD x.2.2.1 [], x.2.2.2))
    scan_numbered (NumberedPolyTWitness.prodMk NumberedPolyTWitness.id'.fst (NumberedPolyTWitness.prodMk hv NumberedPolyTWitness.id'.snd.snd.snd))

end GIR.Complexity.PolyTAdviceConstant
