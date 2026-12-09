import GIR.Complexity.Machine.ProducerOrderedAssignments
import GIR.Complexity.Machine.PhysicalProducerComposition

/-! Link the ordered controller callback to the actual guarded assignment
command. A rejected assignment runs only the measured guard and branch;
it neither constructs factors nor changes the mathematical prefix sum.
An accepted assignment needs the concrete factor-generation and
accumulation trace at the next admitted prefix. -/
namespace GIR.Complexity.PhysicalProducerComposition
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT StructuredCalls
open ProducerControl
open PrefixPolynomialStorage (sumPrefix sumPrefix_all)

def acceptedBody (s : Services) : Code :=
  ProducerControl.seqs [initializeArchive 219,resetInner,innerUnit,s.beginInner,
    ProducerControl.choices factor (visitFactor s),restoreInner,
    clusterStep,s.afterAssignment]

theorem visitAssignment_rejected_eval (s : Services) (d m : Data) (t : Nat)
    (hg : Eval s.assignmentGuard t d m) (hf : m.regs accepted = false) :
    Eval (visitAssignment s) (t+1) d m := by
  unfold visitAssignment
  exact hg.seq (Eval.ite_false hf (Eval.base (StructuredProgram.Eval.skip m)))

theorem visitAssignment_accepted_eval (s : Services) (d m e : Data) (t u : Nat)
    (hg : Eval s.assignmentGuard t d m) (ht : m.regs accepted = true)
    (he : Eval (acceptedBody s) u m e) :
    Eval (visitAssignment s) (t+(u+1)) d e := by
  unfold visitAssignment
  exact hg.seq (Eval.ite_true ht he)

theorem prefix_sum_snoc (emit : List Bool → Option Poly) (pre : Visited) (w : List Bool) :
    sumPrefix emit (recordVisit w pre) (recordVisit w pre).length =
      match emit w with
      | none => sumPrefix emit pre pre.length
      | some q => add (sumPrefix emit pre pre.length) q := by
  simp only [recordVisit,sumPrefix_all,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- The physical signed accumulator is related to the exact source prefix,
not to an arbitrary partial sum or an independently generated polynomial. -/
def ClusterPrefix (emit : List Bool → Option Poly) (R : Poly → Data → Prop)
    (pre : Visited) (d : Data) : Prop :=
  R (sumPrefix emit pre pre.length) d

theorem rejected_prefix (emit : List Bool → Option Poly) (R : Poly → Data → Prop)
    (pre : Visited) (w : List Bool) (d : Data) (h : emit w = none)
    (hr : ClusterPrefix emit R pre d) :
    ClusterPrefix emit R (recordVisit w pre) d := by
  unfold ClusterPrefix
  rw [prefix_sum_snoc,h]
  exact hr

theorem accepted_prefix (emit : List Bool → Option Poly) (R : Poly → Data → Prop)
    (pre : Visited) (w : List Bool) (q : Poly) (d : Data) (h : emit w = some q)
    (hr : R (add (sumPrefix emit pre pre.length) q) d) :
    ClusterPrefix emit R (recordVisit w pre) d := by
  unfold ClusterPrefix
  rw [prefix_sum_snoc,h]
  exact hr

theorem assignment_valid : Valid assignment := by constructor <;> decide

/-- Compose the actual guard and accepted service trace into the ordered
assignment controller contract. In the rejected case no accepted-body
trace is demanded. The remaining premises are the actual guard result,
preserved controller frame, and accepted arithmetic trace; no semantic
callback or freely chosen machine cost appears in the conclusion. -/
theorem visitAssignment_ordered_contract (s : Services)
    (A : Visited → Data → Prop) (G E : Nat) (all : Visited)
    (service : ∀ cap rev pre rest d, all = pre ++ rev.reverse :: rest →
      MaskRep assignment A ⟨0,cap,rev,true,true,pre⟩ d →
      ∃ t m, t ≤ G ∧ Eval s.assignmentGuard t d m ∧
        ((m.regs accepted = false ∧
          MaskRep assignment A ⟨0,cap,rev,true,true,recordVisit rev.reverse pre⟩ m) ∨
         (m.regs accepted = true ∧ ∃ u e, u ≤ E ∧ Eval (acceptedBody s) u m e ∧
          MaskRep assignment A ⟨0,cap,rev,true,true,recordVisit rev.reverse pre⟩ e))) :
    OrderedAssignmentContract assignment (visitAssignment s) A (G+E+1) all := by
  intro cap rev pre rest d hsplit hd
  obtain ⟨t,m,ht,hg,hbranches⟩ := service cap rev pre rest d hsplit hd
  rcases hbranches with ⟨hf,hm⟩ | ⟨hf,u,e,hu,he,hm⟩
  · exact ⟨t+1,m,by omega,visitAssignment_rejected_eval s d m t hg hf,hm⟩
  · exact ⟨t+(u+1),e,by omega,visitAssignment_accepted_eval s d m e t u hg hf he,hm⟩

#print axioms visitAssignment_rejected_eval
#print axioms visitAssignment_accepted_eval
#print axioms prefix_sum_snoc
#print axioms rejected_prefix
#print axioms accepted_prefix
#print axioms assignment_valid
#print axioms visitAssignment_ordered_contract
end GIR.Complexity.PhysicalProducerComposition
