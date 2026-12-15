import GIR.Complexity.Composition.PolyTSparsificationPriority
import GIR.Complexity.Composition.PolyTSparsificationSchedule
import GIR.Complexity.Composition.PolyTVisitComposition
import ToTuring.Poly.IsPoly
import GIR.Complexity.Composition.PolyTDFSDerivation
import GIR.SAT.Sparsification.RawModelCount
import GIR.CNF.Semantics

/-! The actual width-three DFS controller. The frontier is a list of
pending formulas; no reference tree or assignment enumeration is stored.
The generic leaf argument is instantiated by the concrete geographic leaf. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped GIR.CNF PolyTScheduledWidth PolyTSparsificationSyntax
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev Input := Ambient × Formula
abbrev Frontier := Ambient × Nat × List Formula
abbrev Visit := Ambient × Nat × Formula × List Formula

/-! Named views of the existing compiler-supported tuple representation. -/
namespace Visit
abbrev originalVariables (x : Visit) : Ambient := x.1
abbrev threshold (x : Visit) : Nat := x.2.1
abbrev formula (x : Visit) : Formula := x.2.2.1
abbrev pendingFormulas (x : Visit) : List Formula := x.2.2.2
end Visit

def fromFrontier (x : Frontier) : Option Visit :=
  x.2.2.head?.elim none (fun f => some (x.1,x.2.1,f,x.2.2.tail))

def start (x : Input) : Option Visit :=
  some (x.1,sparsificationThreshold x.1.length,normalize x.2,[])

def choice (x : Visit) : Option Candidate := priority (x.2.2.1,x.2.1)

def branchFrontier (p : Visit × Candidate) : Frontier :=
  let children := split p.1.2.2.1 p.2.1 p.2.2
  (p.1.1,p.1.2.1,children.1 :: children.2 :: p.1.2.2.2)

def next (x : Visit) : Option Visit :=
  fromFrontier ((choice x).elim (x.1,x.2.1,x.2.2.2) (fun h => branchFrontier (x,h)))

theorem fromFrontier_poly : PolyT fromFrontier := by
  unfold fromFrontier
  have h : PolyT (fun p : Frontier × Formula => some ((p.1.1,p.1.2.1,p.2,p.1.2.2.tail) : Visit)) := by fun_prop
  exact PolyT.optionElim (PolyT.head? PolyT.id'.snd.snd) (PolyT.const none) h

theorem start_poly : PolyT start := by
  have hid : PolyT (fun x : Input => x) := PolyT.id'
  have ha : PolyT (fun x : Input => x.1) := hid.fst
  have hf : PolyT (fun x : Input => x.2) := hid.snd
  have hm : PolyT (fun x : Input => sparsificationThreshold x.1.length) :=
    PolyT.comp (f := fun a : Ambient => sparsificationThreshold a.length)
      (g := fun x : Input => x.1) sparsificationThreshold_poly ha
  have hn : PolyT (fun x : Input => normalize x.2) := PolyT.comp normalize_poly hf
  have hp : PolyT (fun _ : Input => ([] : List Formula)) := PolyT.const []
  have hvisit : PolyT (fun x : Input =>
      ((x.1,sparsificationThreshold x.1.length,normalize x.2,[]) : Visit)) :=
    PolyT.prodMk ha (PolyT.prodMk hm (PolyT.prodMk hn hp))
  exact PolyT.some' hvisit

theorem choice_poly : PolyT choice := by
  unfold choice
  exact PolyT.comp (g := fun x : Visit => (x.2.2.1,x.2.1)) priority_poly
    (PolyT.prodMk PolyT.id'.snd.snd.fst PolyT.id'.snd.fst)

theorem branchFrontier_poly : PolyT branchFrontier := by
  have h : PolyT (fun p : Visit × Candidate => split p.1.2.2.1 p.2.1 p.2.2) :=
    PolyT.comp (g := fun p : Visit × Candidate => (p.1.2.2.1,p.2.1,p.2.2)) split_poly
      (PolyT.prodMk PolyT.id'.fst.snd.snd.fst PolyT.id'.snd)
  unfold branchFrontier
  exact PolyT.prodMk PolyT.id'.fst.fst (PolyT.prodMk PolyT.id'.fst.snd.fst
    (PolyT.cons' h.fst (PolyT.cons' h.snd PolyT.id'.fst.snd.snd.snd)))

theorem next_poly : PolyT next := by
  unfold next
  exact PolyT.comp fromFrontier_poly (PolyT.optionElim choice_poly
    (PolyT.prodMk PolyT.id'.fst (PolyT.prodMk PolyT.id'.snd.fst PolyT.id'.snd.snd.snd)) branchFrontier_poly)

def leafInput (x : Visit) : Input := (x.1,x.2.2.1)

def visitMachine (D : Stepped Input Nat) : Stepped Visit Nat where
  σ := Unit ⊕ D.σ
  init x := (choice x).elim (.inr (D.init (leafInput x))) (fun _ => .inl ())
  step s := s.elim (fun _ => .inl ()) (fun d => .inr (D.step d))
  out s := s.elim (fun _ => some 0) D.out

@[instance_reducible] def visitCompiler (D : Stepped Input Nat) [IsPolyT D] : IsPolyT (visitMachine D) where
  enc := inferInstanceAs (Enc (Unit ⊕ D.σ))
  carried := inferInstanceAs (Carried (Unit ⊕ D.σ))
  init := by
    have hi := IsPolyT.init (M := D)
    have hl : PolyT leafInput := PolyT.prodMk PolyT.id'.fst PolyT.id'.snd.snd.fst
    change PolyT (fun x : Visit => (choice x).elim (.inr (D.init (leafInput x)) : Unit ⊕ D.σ) (fun _ => .inl ()))
    exact PolyT.optionElim choice_poly (PolyT.inr' (PolyT.comp hi hl)) (PolyT.const (Sum.inl () : Unit ⊕ D.σ))
  step := by
    have hd := IsPolyT.step (M := D)
    change PolyT (fun s : Unit ⊕ D.σ => s.elim (fun _ => (.inl () : Unit ⊕ D.σ)) (fun d => .inr (D.step d)))
    exact PolyT.sumCore (PolyT.const (Sum.inl () : Unit ⊕ D.σ)) (PolyT.inr' hd)
  out := by
    change PolyT (fun s : Unit ⊕ D.σ => s.elim (fun _ => some 0) D.out)
    exact PolyT.sumCore (PolyT.const (some 0)) (IsPolyT.out (M := D))

theorem visit_branch_runs (D : Stepped Input Nat) (x : Visit) (h : choice x = some p) :
    (visitMachine D).Runs x 0 (size ((.inl () : Unit ⊕ D.σ))) 0 := by
  unfold Stepped.Runs
  change (visitMachine D).Reaches _ 0 ((choice x).elim _ _) 0
  rw [h]
  exact .halt rfl le_rfl

private theorem visit_leaf_reaches (D : Stepped Input Nat) {z : D.σ} {T S b : Nat}
    (h : D.Reaches S b z T) : (visitMachine D).Reaches (S+1) b (.inr z) T := by
  induction h with
  | halt ho hs => exact .halt ho (Nat.succ_le_succ hs)
  | step ho hs _ ih => exact .step ho (Nat.succ_le_succ hs) ih

theorem visit_leaf_runs (D : Stepped Input Nat) (x : Visit) (h : choice x = none)
    {T S b : Nat} (hr : D.Runs (leafInput x) T S b) :
    (visitMachine D).Runs x T (S+1) b := by
  unfold Stepped.Runs
  change (visitMachine D).Reaches _ b ((choice x).elim _ _) T
  rw [h]
  exact visit_leaf_reaches D hr

def counter (D : Stepped Input Nat) : Stepped Input Nat :=
  foldWhile start next (visitMachine D) (fun c _ b => c+b) (fun _ => 0)

@[instance_reducible] def counterCompiler (D : Stepped Input Nat) [IsPolyT D] : IsPolyT (counter D) := by
  letI := visitCompiler D
  exact IsPolyT.foldWhile start_poly next_poly (PolyT.add PolyT.id'.fst PolyT.id'.snd.snd) (PolyT.const 0)

#print axioms fromFrontier_poly
#print axioms start_poly
#print axioms choice_poly
#print axioms branchFrontier_poly
#print axioms next_poly
#print axioms visitCompiler
#print axioms visit_branch_runs
#print axioms visit_leaf_runs
#print axioms counterCompiler

/-! Correctness of the actual frontier orbit. -/
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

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
      rw [hscore,Nat.zero_add,← branch_count_eq_sum F p.1 H]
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
