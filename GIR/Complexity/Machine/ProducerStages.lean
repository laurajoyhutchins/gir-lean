import GIR.Complexity.Machine.ProducerFrameComposition

namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT StructuredCalls GIR.Counting

abbrev Predicate (r s : Nat) := State r s → Prop

/-- Proof-only adapter for one choice layer. The only executable operation
at this layer is the fixed choices command. Start and finish are implications
between representations of the same physical state, not additional services. -/
structure ChoiceStage {r s : Nat} (p : Ports r s) (ds : List Nat) (B : Nat)
    (P Q : Predicate r s) where
  Acc : Type
  step : List Nat → Acc → Acc
  rep : Acc → State r s → Prop
  initial : Acc
  leafBudget : Nat
  valid : Valid p
  stable : Stable p rep
  budget : choiceAllowance ds leafBudget ≤ B
  start : ∀ d, P d → ChoiceReady p rep ds initial d
  finish : ∀ d, ChoiceRep p rep
    ⟨ds,[],[],false,false,foldChoices step (ds.map List.range) [] initial⟩ d → Q d

def ChoiceStage.Children {r s : Nat} {p : Ports r s} {ds : List Nat} {B : Nat}
    {P Q : Predicate r s} (stage : ChoiceStage p ds B P Q)
    (child : List Nat → Nat → Predicate r s → Predicate r s → Prop) : Prop :=
  ∀ bs pre z, ChoiceAdmitted ds ⟨[],bs,pre,true,true,z⟩ →
    child pre.reverse stage.leafBudget
      (ChoiceRep p stage.rep ⟨[],bs,pre,true,true,z⟩)
      (ChoiceRep p stage.rep ⟨[],bs,pre,true,true,stage.step pre.reverse z⟩)

theorem ChoiceStage.execute {r s : Nat} {p : Ports r s} {ds : List Nat} {B : Nat}
    {P Q : Predicate r s} (stage : ChoiceStage p ds B P Q) (leaf : Cmd r s)
    (children : stage.Children (fun _ t a b => Service leaf t a b)) :
    Service (choices p leaf) B P Q := by
  have leafOK : ChoiceLeafContract p leaf stage.step stage.rep stage.leafBudget ds := by
    intro bs pre z d had hr
    exact children bs pre z had d hr
  exact ((choiceService p stage.valid leaf stage.step stage.rep stage.stable
    stage.leafBudget ds leafOK stage.initial).weaken stage.budget).consequence
    stage.start stage.finish

structure MaskStage {r s : Nat} (p : Ports r s) (n cap B : Nat)
    (P Q : Predicate r s) where
  Acc : Type
  step : List Bool → Acc → Acc
  rep : Acc → State r s → Prop
  initial : Acc
  leafBudget : Nat
  valid : Valid p
  stable : Stable p rep
  budget : maskAllowance n cap leafBudget ≤ B
  start : ∀ d, P d → MaskReady p rep n cap initial d
  finish : ∀ d, MaskRep p rep
    ⟨n,cap,[],false,false,foldMasks step n cap [] initial⟩ d → Q d

def MaskStage.Children {r s : Nat} {p : Ports r s} {n cap B : Nat}
    {P Q : Predicate r s} (stage : MaskStage p n cap B P Q)
    (child : List Bool → Nat → Predicate r s → Predicate r s → Prop) : Prop :=
  ∀ allowance pre z, pre.length = n → allowance+GIR.RobustRetrieval.weight pre = cap →
    child pre.reverse stage.leafBudget
      (MaskRep p stage.rep ⟨0,allowance,pre,true,true,z⟩)
      (MaskRep p stage.rep ⟨0,allowance,pre,true,true,stage.step pre.reverse z⟩)

theorem MaskStage.execute {r s : Nat} {p : Ports r s} {n cap B : Nat}
    {P Q : Predicate r s} (stage : MaskStage p n cap B P Q) (leaf : Cmd r s)
    (children : stage.Children (fun _ t a b => Service leaf t a b)) :
    Service (masks p leaf) B P Q := by
  have leafOK : MaskLeafContract p leaf stage.step stage.rep stage.leafBudget n cap := by
    intro allowance pre z d hn hc hr
    exact children allowance pre z hn hc d hr
  exact ((maskService p stage.valid leaf stage.step stage.rep stage.stable
    stage.leafBudget n cap leafOK stage.initial).weaken stage.budget).consequence
    stage.start stage.finish

/-- Local width is the actual caller-supplied width, not a global
assignment loop. Only these three commands require service witnesses. -/
def ClusterPlan {r s : Nat} (assignment : Ports r s)
    (beginCluster visitAssignment endCluster : Cmd r s) (n B : Nat)
    (P Q : Predicate r s) : Prop :=
  ∃ (R S : Predicate r s) (U L V : Nat), U+L+V ≤ B ∧
    Service beginCluster U P R ∧ Service endCluster V S Q ∧
    ∃ stage : MaskStage assignment n n L R S,
      stage.Children (fun _ t a b => Service visitAssignment t a b)

private theorem emptySeq {r s : Nat} (P : Predicate r s) : Service (.base .skip) 0 P P :=
  fun d hd => ⟨0,d,Nat.le_refl 0,.base (.skip _),hd⟩

theorem ClusterPlan.execute {r s : Nat} {assignment : Ports r s}
    {beginCluster visitAssignment endCluster : Cmd r s} {n B : Nat}
    {P Q : Predicate r s}
    (h : ClusterPlan assignment beginCluster visitAssignment endCluster n B P Q) :
    Service (seqs [beginCluster,assignments assignment visitAssignment,endCluster]) B P Q := by
  obtain ⟨R,S,U,L,V,hcost,hbegin,hend,stage,hchildren⟩ := h
  have he := hbegin.seq ((stage.execute visitAssignment hchildren).seq (hend.seq (emptySeq Q)))
  exact he.weaken (by omega)

/-- Only beginBatch and endBatch are new services. Each color callback
is discharged by its assignment stage and three cluster services. -/
def BatchPlan {r s : Nat} (color assignment : Ports r s)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd r s)
    (colors : Nat) (localWidth : Nat → Nat) (B : Nat) (P Q : Predicate r s) : Prop :=
  ∃ (R S : Predicate r s) (U L V : Nat), U+L+V ≤ B ∧
    Service beginBatch U P R ∧ Service endBatch V S Q ∧
    ∃ stage : ChoiceStage color [colors] L R S,
      stage.Children (fun w t a b => ClusterPlan assignment beginCluster visitAssignment
        endCluster (localWidth (w.headD 0)) t a b)

theorem BatchPlan.execute {r s : Nat} {color assignment : Ports r s}
    {beginBatch beginCluster visitAssignment endCluster endBatch : Cmd r s}
    {colors : Nat} {localWidth : Nat → Nat} {B : Nat} {P Q : Predicate r s}
    (h : BatchPlan color assignment beginBatch beginCluster visitAssignment endCluster endBatch
      colors localWidth B P Q) :
    Service (seqs [beginBatch,choices color
      (seqs [beginCluster,assignments assignment visitAssignment,endCluster]),endBatch]) B P Q := by
  obtain ⟨R,S,U,L,V,hcost,hbegin,hend,stage,hchildren⟩ := h
  have he := stage.execute (seqs [beginCluster,assignments assignment visitAssignment,endCluster]) (by
    intro bs pre z had
    exact ClusterPlan.execute (hchildren bs pre z had))
  exact (hbegin.seq (he.seq (hend.seq (emptySeq Q)))).weaken (by omega)

/-- The six actual enumeration domains. Input/output relations and local
service contracts are supplied by the linked arithmetic workstreams.
No execution of any enumeration command is assumed. -/
def ProducerPlan {r s : Nat} (eta axis gamma mask color assignment : Ports r s)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd r s)
    (radices : List Nat) (width incidences cap colors : Nat) (localWidth : Nat → Nat → Nat)
    (B : Nat) (P Q : Predicate r s) : Prop :=
  ∃ etaStage : ChoiceStage eta radices B P Q,
    etaStage.Children (fun _ t a b =>
      ∃ axisStage : ChoiceStage axis [width] t a b,
        axisStage.Children (fun w t a b =>
          ∃ gammaStage : ChoiceStage gamma radices t a b,
            gammaStage.Children (fun _ t a b =>
              ∃ maskStage : MaskStage mask incidences cap t a b,
                maskStage.Children (fun _ t a b =>
                  BatchPlan color assignment beginBatch beginCluster visitAssignment endCluster endBatch
                    colors (localWidth (w.headD 0)) t a b))))

theorem ProducerPlan.execute {r s : Nat} {eta axis gamma mask color assignment : Ports r s}
    {beginBatch beginCluster visitAssignment endCluster endBatch : Cmd r s}
    {radices : List Nat} {width incidences cap colors : Nat} {localWidth : Nat → Nat → Nat}
    {B : Nat} {P Q : Predicate r s}
    (h : ProducerPlan eta axis gamma mask color assignment beginBatch beginCluster visitAssignment
      endCluster endBatch radices width incidences cap colors localWidth B P Q) :
    Service (producer eta axis gamma mask color assignment beginBatch beginCluster visitAssignment
      endCluster endBatch) B P Q := by
  obtain ⟨e,he⟩ := h
  unfold producer
  apply e.execute
  intro bs pre z had
  obtain ⟨a,ha⟩ := he bs pre z had
  apply a.execute
  intro bs pre z had
  obtain ⟨g,hg⟩ := ha bs pre z had
  apply g.execute
  intro bs pre z had
  obtain ⟨m,hm⟩ := hg bs pre z had
  apply m.execute
  intro allowance pre z hn hc
  exact BatchPlan.execute (hm allowance pre z hn hc)

#print axioms ChoiceStage.execute
#print axioms MaskStage.execute
#print axioms ClusterPlan.execute
#print axioms BatchPlan.execute
#print axioms ProducerPlan.execute
end GIR.Complexity.ProducerControl
