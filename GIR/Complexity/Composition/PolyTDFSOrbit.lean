import GIR.Complexity.Composition.PolyTDFS
import GIR.Complexity.Composition.PolyTDFSDerivation
import GIR.SAT.Sparsification.RawModelCount
import GIR.CNF.Semantics

/-! A derivation describes the actual frontier orbit, without storing any
reference computation in the program. Each subtree consumes its own frontier
entry and leaves the pending siblings untouched. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped GIR.CNF PolyTSparsificationSyntax PolyTScheduledWidth
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The score is a proof specification only. The executable uses the
concrete leaf machine, and branch visits have zero score. -/
def score (x : Visit) : Nat :=
  if choice x = none then GIR.CNF.modelCount x.1.length x.2.2.1 else 0

theorem represented_modelCount {n : Nat} {f : Formula} {F : TFormula n}
    (hr : represented f F) : GIR.CNF.modelCount n f = SAT.count F := by
  obtain ⟨g,hg,hF⟩ := represented_lift hr
  have hg' : GIR.SAT.Sparsification.toGIR g = f := hg
  have h := GIR.SAT.Sparsification.rawCount_eq_listModelCount g
  rw [hg'] at h
  change SAT.count (ExecCNF.formulaSet g) = GIR.CNF.modelCount n f at h
  rw [hF] at h
  exact h.symm

/-- Finite orbit segment ending just before the supplied continuation. -/
inductive Segment : Option Visit → List Visit → Option Visit → Prop
  | nil (s) : Segment s [] s
  | cons {x xs s} : Segment (next x) xs s → Segment (some x) (x::xs) s

theorem Segment.append {s t u : Option Visit} {xs ys : List Visit}
    (h : Segment s xs t) (h' : Segment t ys u) : Segment s (xs++ys) u := by
  induction h with
  | nil => exact h'
  | cons h ih => exact .cons (ih h')

theorem Segment.orbit {s : Option Visit} {xs : List Visit} (h : Segment s xs none) : Orbit next s xs := by
  generalize he : (none : Option Visit) = t at h
  induction h with
  | nil s => subst s; exact .nil
  | cons h ih => exact .cons (ih he)

/-- Every visit carries the original ambient dimension, threshold, and
normalized typed representation for its current and pending formulas. -/
def GoodVisit (a : Ambient) (m : Nat) (x : Visit) : Prop :=
  x.1 = a ∧ x.2.1 = m ∧
  (∃ F : TFormula a.length, Normalized x.2.2.1 F) ∧
  (∀ g ∈ x.2.2.2, ∃ G : TFormula a.length, Normalized g G)

/-- A subtree's exact visit segment. The length is the source tree's node
count, the leaf scores sum to its exact model count, and the frontier
length is at most the entering pending length plus the root literal mass.
The mass bound is polynomial, independent of the size of the proof tree. -/
theorem ConcreteDerivation.segment {a : Ambient} {m : Nat} {f : Formula}
    {F : TFormula a.length} {t : BranchTree.Tree} (h : ConcreteDerivation m f F t) (hm : 2 ≤ m)
    (rest : List Formula) (hrest : ∀ g ∈ rest, ∃ G : TFormula a.length, Normalized g G) :
    ∃ xs : List Visit,
      Segment (some (a,m,f,rest)) xs (fromFrontier (a,m,rest)) ∧
      xs.length = t.nodeCount ∧
      (xs.map score).sum = SAT.count F ∧
      (∀ x ∈ xs, GoodVisit a m x ∧ x.2.2.2.length ≤ rest.length + SunflowerBranch.literalMass F) := by
  induction h generalizing rest with
  | @leaf f F hv hs =>
    let x : Visit := (a,m,f,rest)
    have hx : choice x = none := hs
    have hn : next x = fromFrontier (a,m,rest) := by
      unfold next; rw [hx]; rfl
    refine ⟨[x],.cons (by rw [hn]; exact .nil _),rfl,?_,?_⟩
    · simp [score,hx,x,represented_modelCount hv.repr]
    · intro y hy
      have he : y = x := by simpa using hy
      subst y
      exact ⟨⟨rfl,rfl,⟨F,hv⟩,hrest⟩,Nat.le_add_right _ _⟩
  | @branch f F p H A B hv hs hp hA hB ihA ihB =>
    let x : Visit := (a,m,f,rest)
    let l := (split f p.1 p.2).1
    let r := (split f p.1 p.2).2
    have hx : choice x = some p := hs
    have hn : next x = some (a,m,l,r::rest) := by
      unfold next; rw [hx]; rfl
    have hrestA : ∀ g ∈ r::rest, ∃ G : TFormula a.length, Normalized g G := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨_,hB.normalized⟩
      · exact hrest g hg
    obtain ⟨xs,hxs,hxl,hxc,hxv⟩ := ihA (r::rest) hrestA
    obtain ⟨ys,hys,hyl,hyc,hyv⟩ := ihB rest hrest
    have hs' : Segment (some (a,m,l,r::rest)) xs (some (a,m,r,rest)) := hxs
    have ht' := hs'.append hys
    refine ⟨x::(xs++ys),.cons (by rw [hn]; exact ht'),?_,?_,?_⟩
    · simp only [List.length_cons,List.length_append,hxl,hyl,BranchTree.Tree.nodeCount]; omega
    · simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append,hxc,hyc]
      have hscore : score x = 0 := by simp [score,hx]
      rw [hscore,Nat.zero_add,← DisjointBranch.count_children F p.1 H]
    · have hdecrease := priority_mass_decrease hm hp
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨⟨rfl,rfl,⟨F,hv⟩,hrest⟩,Nat.le_add_right _ _⟩
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨hg,hlen⟩ := hxv y hy
          refine ⟨hg,?_⟩
          simp only [List.length_cons] at hlen
          omega
        · obtain ⟨hg,hlen⟩ := hyv y hy
          exact ⟨hg,by omega⟩

theorem sparsificationTraversal_preserves_modelCount {a : Ambient} {f : Formula} {F : TFormula a.length}
    (hr : represented f F) (hw : SAT.WidthAtMost 3 F) (hm : 2 ≤ sparsificationThreshold a.length) :
    ∃ t : BranchTree.Tree, ∃ xs : List Visit,
      ConcreteDerivation (sparsificationThreshold a.length) (normalize f) (SAT.normalize F) t ∧
      Orbit next (start (a,f)) xs ∧ xs.length = t.nodeCount ∧
      (xs.map score).sum = SAT.count F ∧
      (∀ x ∈ xs, GoodVisit a (sparsificationThreshold a.length) x ∧
        (Visit.pendingFormulas x).length ≤ SunflowerBranch.literalMass (SAT.normalize F)) := by
  obtain ⟨t,ht⟩ := exists_concreteDerivation hm (Normalized.initial hr hw)
  obtain ⟨xs,hxs,hlen,hcount,hgood⟩ := ConcreteDerivation.segment ht hm [] (by simp)
  have hseg : Segment (start (a,f)) xs none := hxs
  refine ⟨t,xs,ht,hseg.orbit,hlen,?_,?_⟩
  · simpa [SAT.count_normalize] using hcount
  · simpa using hgood

#print axioms represented_modelCount
#print axioms ConcreteDerivation.segment
#print axioms sparsificationTraversal_preserves_modelCount
end GIR.Complexity.PolyTDFS
