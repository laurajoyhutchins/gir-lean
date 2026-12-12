import GIR.SAT.Sparsification.ListSyntax

/-! Concrete fixed-width priority scan, independent of compiler certificates. -/
namespace GIR.Complexity.PolyTSparsificationSyntax
open GIR.CNF
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

abbrev Candidate := Nat × Clause
abbrev SearchInput := Formula × Nat

def singletons (f : Formula) : List Clause := f.flatten.map fun l => [l]
def pairs (f : Formula) : List Clause :=
  f.flatten.flatMap fun l => (f.flatten.filter fun r => l != r).map fun r => [l,r]
def candidates (f : Formula) : List Candidate :=
  ((singletons f).map fun h => (2,h)) ++ ((pairs f).map fun h => (3,h)) ++
    ((singletons f).map fun h => (3,h))
def threshold (m : Nat) (p : Candidate) : Nat :=
  bif p.1 == 3 && p.2.length == 1 then m*m else m

def violates (x : SearchInput) (p : Candidate) : Bool :=
  decide (threshold x.2 p ≤ (selected x.1 p.1 p.2).length)
def priority (x : SearchInput) : Option Candidate :=
  (candidates x.1).find? (violates x)

/-- Every possible nonempty proper width-three core is represented by one
of the three fixed priority classes. Candidate duplicates do not matter. -/
theorem mem_candidates_single (f : Formula) (l : Literal) (hl : l ∈ f.flatten) :
    (2,[l]) ∈ candidates f ∧ (3,[l]) ∈ candidates f := by
  have hs : [l] ∈ singletons f := List.mem_map.mpr ⟨l,hl,rfl⟩
  constructor <;> simp only [candidates,List.mem_append,List.mem_map] <;>
    first | exact Or.inl (Or.inl ⟨[l],hs,rfl⟩) | exact Or.inr ⟨[l],hs,rfl⟩

theorem mem_candidates_pair (f : Formula) (l r : Literal)
    (hl : l ∈ f.flatten) (hr : r ∈ f.flatten) (hne : l ≠ r) :
    (3,[l,r]) ∈ candidates f := by
  have hp : [l,r] ∈ pairs f := by
    apply List.mem_flatMap.mpr
    refine ⟨l,hl,List.mem_map.mpr ⟨r,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨hr,by simpa using hne⟩
  simp only [candidates,List.mem_append,List.mem_map]
  exact Or.inl (Or.inr ⟨[l,r],hp,rfl⟩)

/-- A returned candidate really crosses its exact threshold. -/
theorem priority_sound (x : SearchInput) (p : Candidate) (h : priority x = some p) :
    p ∈ candidates x.1 ∧ threshold x.2 p ≤ (selected x.1 p.1 p.2).length := by
  change (candidates x.1).find? (violates x) = some p at h
  have hv : violates x p = true := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true hv⟩

/-- A terminal result rules out every candidate of all three classes. -/
theorem priority_none (x : SearchInput) (h : priority x = none) :
    ∀ p ∈ candidates x.1, (selected x.1 p.1 p.2).length < threshold x.2 p := by
  intro p hp
  have hn := (List.find?_eq_none.mp h) p hp
  simpa [violates] using hn

/-- The scan never reaches width three while a width-two singleton violates. -/
theorem priority_width_two_first (x : SearchInput) (p : Candidate)
    (h : priority x = some p) (hp : p.1 = 3) :
    ∀ l ∈ x.1.flatten, (selected x.1 2 [l]).length < x.2 := by
  let a := (singletons x.1).map fun h => ((2 : Nat),h)
  have ha : a.find? (violates x) = none := by
    cases he : a.find? (violates x) with
    | none => rfl
    | some q =>
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨c,_,hc⟩ := List.mem_map.mp hm
      have hq : q.1 = 2 := by rw [← hc]
      have hs : priority x = some q := by
        unfold priority candidates
        simp only [List.find?_append]
        change ((a.find? (violates x)).or _).or _ = _
        rw [he]
        rfl
      rw [h] at hs
      have hEq := congrArg Prod.fst (Option.some.inj hs)
      rw [hp,hq] at hEq
      contradiction
  intro l hl
  have hm : (2,[l]) ∈ a := List.mem_map.mpr ⟨[l],List.mem_map.mpr ⟨l,hl,rfl⟩,rfl⟩
  have hn := List.find?_eq_none.mp ha _ hm
  simpa [violates,threshold] using hn

/-- Among width-three clauses, proper two-literal cores precede singletons. -/
theorem priority_pair_first (x : SearchInput) (p : Candidate)
    (h : priority x = some p) (hp : p.1 = 3) (hlen : p.2.length = 1) :
    ∀ l r : Literal, l ∈ x.1.flatten → r ∈ x.1.flatten → l ≠ r →
      (selected x.1 3 [l,r]).length < x.2 := by
  let a := (singletons x.1).map fun c => ((2 : Nat),c)
  let b := (pairs x.1).map fun c => ((3 : Nat),c)
  have ha : a.find? (violates x) = none := by
    apply List.find?_eq_none.mpr
    intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hc
    have hz := priority_width_two_first x p h hp l hl
    simpa [violates,threshold] using hz
  have hb : b.find? (violates x) = none := by
    cases he : b.find? (violates x) with
    | none => rfl
    | some q =>
      have hm := List.mem_of_find?_eq_some he
      obtain ⟨c,hc,hq⟩ := List.mem_map.mp hm
      obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hc
      obtain ⟨r,_,hr⟩ := List.mem_map.mp hl
      have hqLen : q.2.length = 2 := by rw [← hq,← hr]; rfl
      have hs : priority x = some q := by
        unfold priority candidates
        simp only [List.find?_append]
        change ((a.find? (violates x)).or (b.find? (violates x))).or _ = _
        rw [ha,he]
        rfl
      rw [h] at hs
      have hEq := congrArg (fun q : Candidate => q.2.length) (Option.some.inj hs)
      rw [hlen,hqLen] at hEq
      contradiction
  intro l r hl hr hne
  have hc : [l,r] ∈ pairs x.1 := by
    apply List.mem_flatMap.mpr
    exact ⟨l,hl,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simpa using hne⟩,rfl⟩⟩
  have hm : (3,[l,r]) ∈ b := List.mem_map.mpr ⟨[l,r],hc,rfl⟩
  have hn := List.find?_eq_none.mp hb _ hm
  simpa [violates,threshold] using hn

#print axioms mem_candidates_single
#print axioms mem_candidates_pair
#print axioms priority_sound
#print axioms priority_none
#print axioms priority_width_two_first
#print axioms priority_pair_first
end GIR.Complexity.PolyTSparsificationSyntax
