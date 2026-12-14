import GIR.Complexity.Geography.PolyTAdviceConstant
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Numbered counterpart of the original compiler certificate, with unchanged operations and proof bounds. -/
namespace GIR.Complexity.PolyTAdviceConstant
open Groundwork GIR.RobustRetrieval
open GIR.Geography
open PolyTWitness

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
def subset_numbered : PolyTWitness (fun p : Mask × Mask => subset p.1 p.2) := by
  let hz : PolyTWitness (fun p : Mask × Mask => p.1.zip p.2) := PolyTWitness.zip PolyTWitness.id'.fst PolyTWitness.id'.snd
  let ha : PolyTWitness (fun p : Mask × Mask => (p.1.zip p.2).all (fun q => !q.1 || q.2)) :=
    PolyTWitness.all (f := fun (_ : Mask × Mask) (q : Bool × Bool) => !q.1 || q.2) (by numbered_fun) hz
  let hl : PolyTWitness (fun p : Mask × Mask => decide (p.1.length = p.2.length)) :=
    PolyTWitness.decide_eq (PolyTWitness.length PolyTWitness.id'.fst) (PolyTWitness.length PolyTWitness.id'.snd)
  exact (PolyTWitness.and' hl ha).congr (fun p => (subset_zip p.1 p.2).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem weight_count (u : Mask) : weight u = u.countP id := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [weight, ih, Nat.add_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def weight_numbered : PolyTWitness (weight : Mask → Nat) := by
  let h : PolyTWitness (fun u : Mask => u.countP id) :=
    PolyTWitness.countP (f := fun (_ : Mask) (b : Bool) => b) PolyTWitness.id'.snd PolyTWitness.id'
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
def signed_sum_numbered : PolyTWitness (fun xs : List Int => xs.sum) := by
  let h : PolyTWitness (fun xs : List Int => xs.foldl (·+·) (0 : Int)) := by
    refine PolyTWitness.foldlAddBound (g := fun (_ : List Int) a z => a+z) PolyTWitness.id'
      (PolyTWitness.const 0) (PolyTWitness.addZ PolyTWitness.id'.snd.fst PolyTWitness.id'.snd.snd) ⟨id, PBWitness.id', ?_⟩
    intro xs a z hz
    exact (GIR.AnthropicProbe.signedAdd_len a z).trans (Nat.add_le_add_left (len_le_of_mem hz) _)
  exact h.congr (fun xs => by rw [signed_sum_fold, Int.zero_add])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def scan_numbered : PolyTWitness (fun p : Input => scan p.1 p.2.1 p.2.2) := by
  let Contribution := Input × (Mask × Int)
  let hs : PolyTWitness (fun q : Contribution => subset q.2.1 q.1.2.2) :=
    PolyTWitness.comp (g := fun q : Contribution => (q.2.1,q.1.2.2)) subset_numbered
      (PolyTWitness.prodMk PolyTWitness.id'.snd.fst PolyTWitness.id'.fst.snd.snd)
  let hw : PolyTWitness (fun q : Contribution => weight q.2.1) :=
    PolyTWitness.comp (g := fun q : Contribution => q.2.1) weight_numbered PolyTWitness.id'.snd.fst
  let hp : PolyTWitness (fun q : Contribution => decide (weight q.2.1 % 2 = 0)) :=
    PolyTWitness.decide_eq (PolyTWitness.mod hw (PolyTWitness.const 2)) (PolyTWitness.const 0)
  let hsign : PolyTWitness (fun q : Contribution => if weight q.2.1 % 2 = 0 then q.2.2 else -q.2.2) :=
    (PolyTWitness.cond' hp PolyTWitness.id'.snd.snd (PolyTWitness.negZ PolyTWitness.id'.snd.snd)).congr (fun q => by split <;> simp_all)
  let hc : PolyTWitness (fun q : Contribution => if subset q.2.1 q.1.2.2 then
      (if weight q.2.1 % 2 = 0 then q.2.2 else -q.2.2) else 0) :=
    (PolyTWitness.cond' hs hsign (PolyTWitness.const 0)).congr (fun q => by cases subset q.2.1 q.1.2.2 <;> simp)
  let hm : PolyTWitness (fun p : Input => (p.1.zip p.2.1).map (fun q =>
      if subset q.1 p.2.2 then (if weight q.1 % 2 = 0 then q.2 else -q.2) else 0)) :=
    PolyTWitness.map hc (PolyTWitness.zip PolyTWitness.id'.fst PolyTWitness.id'.snd.fst)
  exact PolyTWitness.comp signed_sum_numbered hm

open GIR.Geography

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def callback_numbered : PolyTWitness callback := by
  let hv : PolyTWitness (fun x : CallbackInput => x.2.1.getD x.2.2.1 []) :=
    PolyTWitness.getD PolyTWitness.id'.snd.fst PolyTWitness.id'.snd.snd.fst (PolyTWitness.const [])
  exact PolyTWitness.comp (g := fun x : CallbackInput => (x.1, x.2.1.getD x.2.2.1 [], x.2.2.2))
    scan_numbered (PolyTWitness.prodMk PolyTWitness.id'.fst (PolyTWitness.prodMk hv PolyTWitness.id'.snd.snd.snd))

end GIR.Complexity.PolyTAdviceConstant
