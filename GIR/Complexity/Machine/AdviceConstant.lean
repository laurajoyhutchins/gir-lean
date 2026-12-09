import GIR.Geography.PreparedRetrieval
import GIR.Complexity.Machine.RetrievalCursorReload

/-! The local advice constant can be evaluated by a single scan of the
transmitted low-order keys. The proof may refer to all binary words;
the executable scan only visits hintKeys. No high-order subset enumeration
is required at runtime. -/
namespace GIR.Complexity.AdviceConstant
open GIR.RobustRetrieval

def paritySign (u : Mask) (z : Int) : Int :=
  if weight u % 2 = 0 then z else -z

theorem paritySign_false (u : Mask) (z : Int) :
    paritySign (false::u) z = paritySign u z := by
  simp [paritySign,weight]

theorem paritySign_true (u : Mask) (z : Int) :
    paritySign (true::u) z = -paritySign u z := by
  unfold paritySign
  simp only [weight,ite_true]
  by_cases h : weight u % 2 = 0
  · have hh : (1+weight u)%2 ≠ 0 := by omega
    simp [h,hh]
  · have hh : (1+weight u)%2 = 0 := by omega
    simp [h,hh]

def contribution (s : Mask) (u : Mask) (z : Int) : Int :=
  if subset u s then paritySign u z else 0

private theorem sum_map_zero (xs : List α) :
    (xs.map (fun _ => (0 : Int))).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem sum_map_neg (xs : List α) (f : α → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

/-- Mathematical expansion of the signed fold, independent of the
cutoff and without using the full expansion as executable code. -/
theorem signedFold_words (s : Mask) (f : Mask → Int) :
    signedFold s f = ((words s.length).map (fun u => contribution s u (f u))).sum := by
  induction s generalizing f with
  | nil => simp [signedFold,words,contribution,subset,paritySign,weight]
  | cons b s ih =>
    simp only [List.length_cons,words,List.map_append,List.sum_append,List.map_map,
      Function.comp_def]
    cases b
    · simp only [signedFold]
      rw [ih (fun u => f (false::u))]
      have he : (words s.length).map (fun u => contribution (false::s) (false::u) (f (false::u))) =
          (words s.length).map (fun u => contribution s u (f (false::u))) := by
        apply List.map_congr_left
        intro u _
        simp [contribution,subset,paritySign_false]
      have hz : (words s.length).map (fun u => contribution (false::s) (true::u) (f (true::u))) =
          (words s.length).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro u _
        simp [contribution,subset]
      rw [he,hz,sum_map_zero,Int.add_zero]
    · simp only [signedFold]
      rw [ih (fun u => f (false::u)),ih (fun u => f (true::u))]
      have he : (words s.length).map (fun u => contribution (true::s) (false::u) (f (false::u))) =
          (words s.length).map (fun u => contribution s u (f (false::u))) := by
        apply List.map_congr_left
        intro u _
        simp [contribution,subset,paritySign_false]
      have hn : (words s.length).map (fun u => contribution (true::s) (true::u) (f (true::u))) =
          (words s.length).map (fun u => -contribution s u (f (true::u))) := by
        apply List.map_congr_left
        intro u _
        cases h : subset u s <;> simp [contribution,subset,h,paritySign_true]
      rw [he,hn,sum_map_neg]
      omega

private theorem contribution_zero (s u : Mask) :
    contribution s u 0 = 0 := by
  unfold contribution paritySign
  split <;> split <;> simp

private theorem filtered_sum (s : Mask) (d : Nat) (ks : List Mask) (f : Mask → Int) :
    (ks.map (fun u => contribution s u (if weight u ≤ d then f u else 0))).sum =
      ((ks.filter fun u => weight u ≤ d).map (fun u => contribution s u (f u))).sum := by
  induction ks with
  | nil => rfl
  | cons u ks ih =>
    by_cases h : weight u ≤ d <;>
      simp [h,ih,contribution_zero]

/-- A one-pass ordered-key specification for the actual advice constant. -/
theorem constant_keys (s : Mask) (d : Nat) (f : Mask → Int) :
    GIR.Linear.constant s d f =
      ((hintKeys s.length d).map (fun u => contribution s u (f u))).sum := by
  unfold GIR.Linear.constant
  rw [signedFold_words,filtered_sum]
  rfl

def scan (s : Mask) (ks : List Mask) (vs : List Int) : Int :=
  ((ks.zip vs).map (fun p => contribution s p.1 p.2)).sum

private theorem lookup_zip (ks : List Mask) (vs : List Int)
    (hn : ks.Nodup) (hl : ks.length = vs.length) :
    (ks.map (lookup ks vs)) = vs := by
  induction ks generalizing vs with
  | nil => cases vs <;> simp_all
  | cons k ks ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have hn' := List.nodup_cons.mp hn
      have hmap : ks.map (lookup (k::ks) (v::vs)) = ks.map (lookup ks vs) := by
        apply List.map_congr_left
        intro u hu
        have hne : k ≠ u := fun h => hn'.1 (h ▸ hu)
        simp [lookup,hne]
      simp only [List.map_cons,lookup,if_true]
      rw [hmap,ih vs hn'.2 (by simpa using hl)]

private theorem zip_map_sum (s : Mask) (ks : List Mask) (f : Mask → Int) :
    scan s ks (ks.map f) = (ks.map (fun u => contribution s u (f u))).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [scan] at ih ⊢; rw [ih]

theorem scan_exact (s : Mask) (d : Nat) (vs : List Int)
    (hl : (hintKeys s.length d).length = vs.length) :
    scan s (hintKeys s.length d) vs =
      GIR.Linear.constant s d (lookup (hintKeys s.length d) vs) := by
  let ks := hintKeys s.length d
  have hn : ks.Nodup := List.Nodup.sublist List.filter_sublist (words_nodup s.length)
  have hv := lookup_zip ks vs hn hl
  rw [constant_keys]
  change scan s ks vs = _
  have hh := zip_map_sum s ks (lookup ks vs)
  rw [hv] at hh
  exact hh

example : scan [true,false] [[false,false],[true,false]] [7,3] = 4 := by decide
example : scan [false,true] [[false,false],[true,false]] [7,3] = 7 := by decide
example : scan [true,true] [[false,false],[true,false],[false,true],[true,true]] [8,5,4,2] = 1 := by decide

#print axioms signedFold_words
#print axioms constant_keys
#print axioms scan_exact
end GIR.Complexity.AdviceConstant
