import GIR.Complexity.Machine.ProducerChoiceExecution

namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.Counting

/-- A measured Hoare contract for fixed code. The relation describes
actual input and output machine data, not an assigned cost function. -/
def Service {r s : Nat} (cmd : Cmd r s) (B : Nat)
    (P Q : State r s → Prop) : Prop :=
  ∀ d, P d → ∃ t next, t ≤ B ∧ Eval cmd t d next ∧ Q next

theorem Service.seq {r s : Nat} {a b : Cmd r s} {A B : Nat}
    {P Q R : State r s → Prop} (ha : Service a A P Q) (hb : Service b B Q R) :
    Service (.seq a b) (A+B) P R := by
  intro d hd
  obtain ⟨u,m,hu,he,hm⟩ := ha d hd
  obtain ⟨v,next,hv,hf,hn⟩ := hb m hm
  exact ⟨u+v,next,by omega,.seq he hf,hn⟩

theorem Service.weaken {r s : Nat} {c : Cmd r s} {A B : Nat}
    {P Q : State r s → Prop} (h : Service c A P Q) (hab : A ≤ B) : Service c B P Q := by
  intro d hd
  obtain ⟨t,next,ht,he,hn⟩ := h d hd
  exact ⟨t,next,Nat.le_trans ht hab,he,hn⟩

theorem Service.consequence {r s : Nat} {c : Cmd r s} {B : Nat}
    {P Q P' Q' : State r s → Prop} (h : Service c B P Q)
    (hp : ∀ d, P' d → P d) (hq : ∀ d, Q d → Q' d) : Service c B P' Q' := by
  intro d hd
  obtain ⟨t,next,ht,he,hn⟩ := h d (hp d hd)
  exact ⟨t,next,ht,he,hq next hn⟩

def MaskReady {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (n cap : Nat) (z : β) (d : State r s) : Prop :=
  ∃ down running, MaskRep p A ⟨n,cap,[],down,running,z⟩ d

def ChoiceReady {r s : Nat} (p : Ports r s) (A : β → State r s → Prop)
    (ds : List Nat) (z : β) (d : State r s) : Prop :=
  ∃ down running, ChoiceRep p A ⟨ds,[],[],down,running,z⟩ d

def maskAllowance (n cap B : Nat) : Nat := (2*maskNodeCount n cap)*(B+11)+3

def choiceAllowance (ds : List Nat) (B : Nat) : Nat := (2*choiceNodes ds)*(B+3*ds.sum+13)+3

theorem maskService {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B n cap : Nat) (contract : MaskLeafContract p leaf f A B n cap) (z : β) :
    Service (masks p leaf) (maskAllowance n cap B) (MaskReady p A n cap z)
      (MaskRep p A ⟨n,cap,[],false,false,foldMasks f n cap [] z⟩) := by
  intro d hd
  obtain ⟨down,running,h⟩ := hd
  exact masks_eval p v leaf f A stable B n cap contract down running z d h

theorem choiceService {r s : Nat} (p : Ports r s) (v : Valid p) (leaf : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (B : Nat) (ds : List Nat) (contract : ChoiceLeafContract p leaf f A B ds) (z : β) :
    Service (choices p leaf) (choiceAllowance ds B) (ChoiceReady p A ds z)
      (ChoiceRep p A ⟨ds,[],[],false,false,foldChoices f (ds.map List.range) [] z⟩) := by
  intro d hd
  obtain ⟨down,running,h⟩ := hd
  exact choices_eval p v leaf f A stable B ds contract down running z d h

private theorem skipService {r s : Nat} (P : State r s → Prop) : Service (.base .skip) 0 P P :=
  fun d hd => ⟨0,d,Nat.le_refl 0,.base (.skip _),hd⟩

/-- Actual begin / assignment traversal / end-cluster program. This
charges the full local width (including rejected local checks) and only
assumes the physical begin, leaf and end services. -/
theorem clusterService {r s : Nat} (p : Ports r s) (v : Valid p)
    (beginCluster visitAssignment endCluster : Cmd r s)
    (f : List Bool → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (n B U V : Nat) (z : β) (P Q : State r s → Prop)
    (beginOK : Service beginCluster U P (MaskReady p A n n z))
    (leafOK : MaskLeafContract p visitAssignment f A B n n)
    (endOK : Service endCluster V
      (MaskRep p A ⟨n,n,[],false,false,foldMasks f n n [] z⟩) Q) :
    Service (seqs [beginCluster,assignments p visitAssignment,endCluster])
      (U+(maskAllowance n n B+(V+0))) P Q :=
  beginOK.seq ((maskService p v visitAssignment f A stable B n n leafOK z).seq
    (endOK.seq (skipService Q)))

/-- Actual begin / color traversal / end-batch program. The leaf contract
can be discharged by clusterService; no extra loop-execution assumption
is needed. -/
theorem batchService {r s : Nat} (p : Ports r s) (v : Valid p)
    (beginBatch cluster endBatch : Cmd r s)
    (f : List Nat → β → β) (A : β → State r s → Prop) (stable : Stable p A)
    (colors B U V : Nat) (z : β) (P Q : State r s → Prop)
    (beginOK : Service beginBatch U P (ChoiceReady p A [colors] z))
    (leafOK : ChoiceLeafContract p cluster f A B [colors])
    (endOK : Service endBatch V
      (ChoiceRep p A ⟨[colors],[],[],false,false,foldChoices f ([colors].map List.range) [] z⟩) Q) :
    Service (seqs [beginBatch,choices p cluster,endBatch])
      (U+(choiceAllowance [colors] B+(V+0))) P Q :=
  beginOK.seq ((choiceService p v cluster f A stable B [colors] leafOK z).seq
    (endOK.seq (skipService Q)))

#print axioms Service.seq
#print axioms maskService
#print axioms choiceService
#print axioms clusterService
#print axioms batchService
end GIR.Complexity.ProducerControl
