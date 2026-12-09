import GIR.Complexity.Machine.ProducerServiceComposition

namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls

def registerPorts {r s : Nat} (p : Ports r s) : List (Fin r) :=
  [p.value,p.present,p.down,p.running]
def stackPorts {r s : Nat} (p : Ports r s) : List (Fin s) :=
  [p.remaining,p.budget,p.path]

/-- All live ports, including the scratch registers, of an enclosing
controller are outside the inner controller frame. -/
def DisjointPorts {r s : Nat} (p q : Ports r s) : Prop :=
  (∀ i ∈ registerPorts q, i ∉ registerPorts p) ∧
  (∀ i ∈ stackPorts q, i ∉ stackPorts p)

theorem Outside.register {r s : Nat} {p : Ports r s} {a b : State r s}
    (h : Outside p a b) (i : Fin r) (hi : i ∉ registerPorts p) : b.regs i = a.regs i := by
  simp only [registerPorts,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  exact h.1 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

theorem Outside.stack {r s : Nat} {p : Ports r s} {a b : State r s}
    (h : Outside p a b) (i : Fin s) (hi : i ∉ stackPorts p) : b.stacks i = a.stacks i := by
  simp only [stackPorts,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  exact h.2 i hi.1 hi.2.1 hi.2.2

theorem Outside.trans {r s : Nat} {p : Ports r s} {a b c : State r s}
    (h : Outside p a b) (h' : Outside p b c) : Outside p a c :=
  ⟨fun i hv hp hd hr => (h'.1 i hv hp hd hr).trans (h.1 i hv hp hd hr),
   fun i hn hc hp => (h'.2 i hn hc hp).trans (h.2 i hn hc hp)⟩

/-- An inner controller's port modifications preserve the entire outer
choice representation, provided its accumulator predicate is stable. -/
theorem choiceRep_outside {r s : Nat} (p q : Ports r s) (disjoint : DisjointPorts p q)
    (A : β → State r s → Prop) (stable : Stable p A)
    (c : ChoiceCursor β) (a b : State r s) (h : Outside p a b)
    (hr : ChoiceRep q A c a) : ChoiceRep q A c b := by
  rcases hr with ⟨hR,hD,hN,hC,hP,hA⟩
  refine ⟨?_,?_,?_,?_,?_,stable c.acc a b h hA⟩
  · exact (h.register q.running (disjoint.1 _ (by simp [registerPorts]))).trans hR
  · exact (h.register q.down (disjoint.1 _ (by simp [registerPorts]))).trans hD
  · exact (h.stack q.remaining (disjoint.2 _ (by simp [stackPorts]))).trans hN
  · exact (h.stack q.budget (disjoint.2 _ (by simp [stackPorts]))).trans hC
  · exact (h.stack q.path (disjoint.2 _ (by simp [stackPorts]))).trans hP

theorem maskRep_outside {r s : Nat} (p q : Ports r s) (disjoint : DisjointPorts p q)
    (A : β → State r s → Prop) (stable : Stable p A)
    (c : MaskCursor β) (a b : State r s) (h : Outside p a b)
    (hr : MaskRep q A c a) : MaskRep q A c b := by
  rcases hr with ⟨hR,hD,hN,hC,hP,hA⟩
  refine ⟨?_,?_,?_,?_,?_,stable c.acc a b h hA⟩
  · exact (h.register q.running (disjoint.1 _ (by simp [registerPorts]))).trans hR
  · exact (h.register q.down (disjoint.1 _ (by simp [registerPorts]))).trans hD
  · exact (h.stack q.remaining (disjoint.2 _ (by simp [stackPorts]))).trans hN
  · exact (h.stack q.budget (disjoint.2 _ (by simp [stackPorts]))).trans hC
  · exact (h.stack q.path (disjoint.2 _ (by simp [stackPorts]))).trans hP

/-- Fix all controller-visible state of the outer frame, while allowing
its logical accumulator to evolve through the inner callback. -/
theorem choiceFrame_stable {r s : Nat} (p q : Ports r s) (disjoint : DisjointPorts p q)
    (A : β → State r s → Prop) (stable : Stable p A)
    (ds bs pre : List Nat) (down running : Bool) :
    Stable p (fun z d => ChoiceRep q A ⟨ds,bs,pre,down,running,z⟩ d) := by
  intro z a b h ha
  exact choiceRep_outside p q disjoint A stable _ a b h ha

theorem maskFrame_stable {r s : Nat} (p q : Ports r s) (disjoint : DisjointPorts p q)
    (A : β → State r s → Prop) (stable : Stable p A)
    (n cap : Nat) (pre : List Bool) (down running : Bool) :
    Stable p (fun z d => MaskRep q A ⟨n,cap,pre,down,running,z⟩ d) := by
  intro z a b h ha
  exact maskRep_outside p q disjoint A stable _ a b h ha

#print axioms choiceRep_outside
#print axioms maskRep_outside
#print axioms choiceFrame_stable
#print axioms maskFrame_stable
end GIR.Complexity.ProducerControl
