import GIR.Complexity.Geography.PolyTHintKeys
import GIR.Geography.UnifiedScheme

/-! One actual preparation execution. All placement and incidence fields
come from the existing certificates; only the actual public-key enumeration
is a stepped computation. The direct branch never generates those keys.
The explicit dimensions are part of the typed runtime data. -/
namespace GIR.Complexity.PolyTPreparationRun
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Algebra GIR.Scheme
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTPlacementArithmetic PolyTScheduledWidth

set_option maxHeartbeats 150000
abbrev Input := Ambient × Ambient × GIR.CNF.Formula

/-- The original declared dimension, before occurrence copying. -/
abbrev originalVariableCount (x : Input) : Nat := x.1.length

/-- The dimension of the reduced geographic instance. -/
abbrev reducedVariableCount (x : Input) : Nat := x.2.1.length

abbrev reducedFormula (x : Input) : GIR.CNF.Formula := x.2.2
abbrev Params := Nat × List Unit × Ambient × GIR.CNF.Formula × Nat
abbrev PreparedData := PlacementData × List Mask × List (List SlotData) × List IncidenceData × Nat
abbrev Output := PreparedData × Nat

def encodePrepared (p : Prepared) : PreparedData :=
  (encodePlacement p.placement,p.keys,p.blocks.map (List.map encodeSlot),p.incidences.map encodeIncidence,p.d)

def parameters (x : Input) : Params := (rate x.1,widthList x.1,x.2.1,x.2.2,cutoff x.1)

def threshold (p : Params) : Nat :=
  let K := p.1 ^ p.2.1.length
  3*K+3*K^2*(1+K+K^2+K^3)+K^2*binomFromWidth (p.2.1,p.2.1.length/2)

theorem threshold_eq (p : Params) (k : Nat) (hw : p.2.1.length = 2*k) :
    threshold p = paddingThreshold p.1 k := by
  unfold threshold paddingThreshold databaseSizeRun
  dsimp only
  rw [binomFromWidth_eq,hw,show 2*k/2 = k by omega]

def isDirect (p : Params) : Bool := decide (p.2.2.1.length < threshold p)

def zeroAddress (p : Params) : Address := p.2.1.map (fun _ => 0)

def directIncidences (p : Params) : List IncidenceData :=
  p.2.2.2.1.zipIdx.flatMap fun row => row.1.map fun l =>
    ((row.2,l.1),0,[],l.2,[(l.1,1,zeroAddress p)])

def directData (p : Params) : Output :=
  (((p.1,p.2.1.length/2,p.2.2.1.map (fun _ => zeroAddress p),p.2.2.2.1.map (fun _ => zeroAddress p),[]),
    [],[[]],directIncidences p,0),0)

theorem directData_eq (p : Params) (k : Nat) (hw : p.2.1.length = 2*k) :
    directData p = (encodePrepared (directPrepared p.1 k p.2.2.1.length p.2.2.2.1),0) := by
  have hk : p.2.1.length/2 = k := by omega
  unfold directData encodePrepared directPrepared encodePlacement directIncidences zeroAddress
  dsimp only
  simp only [List.map_const',hw,show 2*k/2 = k by omega,List.map_nil,List.map_cons,encodeIncidence,encodeTerm,List.map_flatMap,List.map_map,Function.comp_def]

def placement (p : Params) : PlacementData :=
  placementData (p.1,p.2.1,p.2.2.1,p.2.2.2.1.map (List.map Prod.fst))

def finish (p : Params × List Mask) : Output :=
  let q := placement p.1
  let ss := q.2.2.2.2
  let ctx := (q.2.2.1,q.2.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2)
  ((q,p.2,copiesData ss,incidencesData (ctx,ss),p.1.2.2.2.2),3*p.1.2.2.1.length/p.1.1)

theorem finish_eq (p : Params) (k : Nat) (hw : p.2.1.length = 2*k) :
    finish (p,hintKeys (2*k) p.2.2.2.2) =
      (encodePrepared (prepare (place p.1 k p.2.2.1.length (p.2.2.2.1.map (List.map Prod.fst))) p.2.2.2.2 p.2.2.2.1),3*p.2.2.1.length/p.1) := by
  unfold finish placement
  dsimp only
  rw [placementData_eq _ _ _ _ _ hw]
  unfold encodePlacement encodePrepared
  dsimp only
  rw [prepare_blocks_eq,prepare_incidences_eq]
  rfl

abbrev State := (Params × PolyTHintKeys.State) ⊕ Output

def begin (p : Params) : State :=
  if isDirect p then .inr (directData p)
  else .inl (p,PolyTHintKeys.init (p.2.1,p.2.2.2.2))

def advance (s : State) : State := s.elim (fun p =>
  (PolyTHintKeys.out p.2).elim (.inl (p.1,PolyTHintKeys.step p.2))
    (fun keys => .inr (finish (p.1,keys)))) Sum.inr

def result (s : State) : Option Output := s.elim (fun _ => none) some

abbrev machine : Stepped Input Output where
  σ := State
  init x := begin (parameters x)
  step := advance
  out := result

/-- Explicit resource bound for the actual preparation run. The key
machine's prefix bound is retained and the final result is charged. -/
theorem finish_reaches (p : Params) (s : PolyTHintKeys.machine.σ) (keys : List Mask) (T S : Nat)
    (h : PolyTHintKeys.machine.Reaches S keys s T) :
    machine.Reaches (max (size p+S+1) (size (finish (p,keys))+1)) (finish (p,keys)) (.inl (p,s)) (T+1) := by
  induction h with
  | @halt s t ho hs =>
    have he : advance (.inl (p,s)) = .inr (finish (p,keys)) := by
      change PolyTHintKeys.out s = some keys at ho
      simp [advance,ho]
    apply Stepped.Reaches.step (M:=machine) (by rfl)
    · change size p+size s+1 ≤ _
      exact (Nat.add_le_add_right (Nat.add_le_add_left hs _) _).trans (le_max_left _ _)
    · change machine.Reaches _ _ (advance (.inl (p,s))) t
      rw [he]
      exact .halt rfl (le_max_right _ _)
  | @step s t ho hs _ ih =>
    have he : advance (.inl (p,s)) = .inl (p,PolyTHintKeys.machine.step s) := by
      change PolyTHintKeys.out s = none at ho
      simp [advance,ho,PolyTHintKeys.machine]
    apply Stepped.Reaches.step (M:=machine) (by rfl)
    · change size p+size s+1 ≤ _
      exact (Nat.add_le_add_right (Nat.add_le_add_left hs _) _).trans (le_max_left _ _)
    · change machine.Reaches _ _ (advance (.inl (p,s))) (t+1)
      rw [he]
      exact ih

def expected (x : Input) : Output :=
  (encodePrepared (scheduledPrepared 1 (rate x.1) (rate x.1) x.2.1.length x.2.2),
    scheduledCap 1 (rate x.1) (rate x.1) x.2.1.length)

def budget (x : Input) : Nat :=
  max (size (parameters x)+2^(PolyTHintKeys.keyExponent x.1.length)+1) (size (expected x)+1)

theorem preparation_runs (x : Input) :
    machine.Runs x (2^(PolyTHintKeys.keyExponent x.1.length)+1) (budget x) (expected x) := by
  let p := parameters x
  let k := universalK (4*rate x.1)
  have hw : p.2.1.length = 2*k := widthList_length x.1
  have ht : threshold p = paddingThreshold (rate x.1) k := threshold_eq p k hw
  change machine.Reaches (budget x) (expected x) (begin p) _
  by_cases hd : x.2.1.length < paddingThreshold (rate x.1) k
  · have h : isDirect p = true := by unfold isDirect; rw [ht]; exact decide_eq_true hd
    have he : directData p = expected x := by
      rw [directData_eq p k hw]
      unfold expected scheduledPrepared scheduledCap
      simp [hd,k,p,parameters]
    simp only [begin,h,ite_true,he]
    exact .halt rfl (le_max_right _ _)
  · have h : isDirect p = false := by unfold isDirect; rw [ht]; exact decide_eq_false hd
    have hkeys := PolyTHintKeys.scheduledKeys_runs_uniform x.1
    have h' : PolyTHintKeys.machine.Reaches (2^(PolyTHintKeys.keyExponent x.1.length))
        (hintKeys (2*k) p.2.2.2.2) (PolyTHintKeys.init (p.2.1,p.2.2.2.2)) (2^(PolyTHintKeys.keyExponent x.1.length)) := hkeys
    have hr := finish_reaches p _ _ _ _ h'
    have he : finish (p,hintKeys (2*k) p.2.2.2.2) = expected x := by
      rw [finish_eq p k hw]
      unfold expected scheduledPrepared scheduledCap
      simp [hd,k,p,parameters,cutoff]
    rw [he] at hr
    simp only [begin,h,Bool.false_eq_true,ite_false]
    exact hr


#print axioms preparation_runs
end GIR.Complexity.PolyTPreparationRun
