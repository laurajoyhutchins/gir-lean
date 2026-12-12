import GIR.Complexity.Composition.PolyTSparsificationPriority
import GIR.Complexity.Composition.PolyTSparsificationSchedule
import GIR.Complexity.Composition.PolyTVisitComposition
import ToTuring.Poly.IsPoly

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

/-- Named views of the existing compiler-supported tuple representation. -/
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
  unfold start
  exact PolyT.some' (PolyT.prodMk PolyT.id'.fst (PolyT.prodMk
    (PolyT.comp (g := fun x : Input => x.1) sparsificationThreshold_poly PolyT.id'.fst)
    (PolyT.prodMk (PolyT.comp normalize_poly PolyT.id'.snd) (PolyT.const []))))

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
end GIR.Complexity.PolyTDFS
