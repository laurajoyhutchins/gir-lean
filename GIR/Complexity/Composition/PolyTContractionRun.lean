import GIR.Complexity.Composition.PolyTDenseTraversal
import GIR.Complexity.Polynomial.PolyTContractionTable
import GIR.Complexity.Representation.PolyTDenseReadout
import GIR.Complexity.Geography.PolyTAdviceConstant

/-! The one signed contraction installed by the outer traversal. The
coefficient table is allocated by an actual loop; cluster assignments and
colors use the existing finite cursors. No cluster table or advice archive
is supplied to this machine. The local assignment transition is exposed
for compiler and bit-resource qualification, rather than called an oracle. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Algebra.OwnershipQuotient
open GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTDenseTraversal PolyTContractionTable PolyTPreparationRun
open PolyTOccupiedCopies PolyTIncidenceProduction PolyTSlotAllocation
open PolyTDensePair PolyTTraversal ProducerControl
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Buffers := List Nat × TableData
abbrev ColorInput := ContractInput × Buffers
abbrev ClusterInput := ColorInput × Nat

def decodeSlot (s : SlotData) : Slot := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩
def decodePlacement (p : PlacementData) : Placement :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.map decodeSlot⟩
def decodeTerm (t : TermData) : LinearTerm := ⟨t.1,t.2.1,t.2.2⟩
def decodeIncidence (i : IncidenceData) : Incidence :=
  ⟨i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.map decodeTerm⟩
def decodePrepared (p : PreparedData) : Prepared :=
  ⟨decodePlacement p.1,p.2.1,p.2.2.1.map (List.map decodeSlot),
    p.2.2.2.1.map decodeIncidence,p.2.2.2.2⟩

@[simp] theorem decodeSlot_encode (s : Slot) : decodeSlot (encodeSlot s) = s := by cases s; rfl
@[simp] theorem decodeTerm_encode (t : LinearTerm) : decodeTerm (encodeTerm t) = t := by cases t; rfl
@[simp] theorem decodePlacement_encode (p : Placement) : decodePlacement (encodePlacement p) = p := by
  cases p
  simp [decodePlacement,encodePlacement,List.map_map,Function.comp_def]
@[simp] theorem decodeIncidence_encode (i : Incidence) : decodeIncidence (encodeIncidence i) = i := by
  cases i
  simp [decodeIncidence,encodeIncidence,List.map_map,Function.comp_def]
@[simp] theorem decodePrepared_encode (p : Prepared) : decodePrepared (encodePrepared p) = p := by
  cases p
  simp [decodePrepared,encodePrepared,List.map_map,Function.comp_def]

/-- The previously qualified advice scan replaces the subset sum in the
actual decoder. This is an equality of the scheme, not a new semantics. -/
def scanView (p : Prepared) : Scheme Incidence Hints :=
  { preparedView p with adviceConstant := fun eta i =>
      PolyTAdviceConstant.scan p.keys eta[i.copy]! i.mask }

theorem scanView_eq (p : Prepared) (hn : p.keys.Nodup)
    (hk : ∀ u ∈ p.keys, weight u ≤ p.d) : scanView p = preparedView p := by
  have h : (fun (eta : Hints) (i : Incidence) => PolyTAdviceConstant.scan p.keys eta[i.copy]! i.mask) =
      (preparedView p).adviceConstant := by
    funext eta i
    exact PolyTAdviceConstant.scan_eq _ _ _ _ hn hk
  unfold scanView
  rw [h]

def prepared (x : ContractInput) : Prepared := decodePrepared x.1.1.1.1.1

def cap (x : ContractInput) : Nat := x.1.1.1.1.2
def axis (x : ContractInput) : Nat := x.1.1.2
def scheme (x : ContractInput) := scanView (prepared x)
def eta (x : ContractInput) : Hints := (scheme x).unpack (x.1.1.1.2.map Int.ofNat)
def gamma (x : ContractInput) : Hints := (scheme x).unpack (x.1.2.map Int.ofNat)
def selected (x : ContractInput) : List (Incidence × Bool) := (scheme x).incidences.zip x.2

def colors (x : ColorInput) : Nat := (scheme x.1).colors

def vars (x : ClusterInput) : List Nat :=
  (List.range (scheme x.1.1).variables.length).filter fun j =>
    ((scheme x.1.1).variables[j]!)[axis x.1.1]! == x.2

def rows (x : ClusterInput) : List Nat :=
  (List.range (scheme x.1.1).predicates.length).filter fun i =>
    ((scheme x.1.1).predicates[i]!)[axis x.1.1]! == x.2

def remotes (x : ClusterInput) : List (Incidence × Bool) :=
  (selected x.1.1).filter fun (i,b) => b &&
    ((scheme x.1.1).variables[((scheme x.1.1).edge i).2]!)[axis x.1.1]! == x.2

def tableAlgebra (x : ColorInput) := algebra (cap x.1) (axis x.1) x.2.1 x.2.2

/-- One actual assignment update, including retrieval admission, local
clause factors, remote factors and the dense product. This is the
remaining local PolyT obligation, not an externally supplied value. -/
def assignmentStep (x : ClusterInput) (acc : TableData) (bits : Mask) : TableData :=
  clusterStepWith (tableAlgebra x.1) (scheme x.1.1) (eta x.1.1) (gamma x.1.1)
    (axis x.1.1) x.2 (selected x.1.1) (vars x) (rows x) (remotes x) acc bits

abbrev AssignmentCursor := ClusterInput × MaskControl

def assignmentStart (x : ClusterInput) : Option AssignmentCursor :=
  PolyTContextLoop.startWith (fun x => maskStart (vars x).length (vars x).length) x

def assignmentNext (p : AssignmentCursor) : Option AssignmentCursor :=
  PolyTContextLoop.nextWith (fun (_ : ClusterInput) c => maskNextOption c) p

def assignmentPayload (p : AssignmentCursor) : Option Mask := maskPayload p.2

def assignmentAdvance (z : TableData) (p : AssignmentCursor) (b : Option Mask) : TableData :=
  b.elim z (assignmentStep p.1 z)

def cluster : Stepped ClusterInput TableData :=
  foldWhile assignmentStart assignmentNext (ofFun assignmentPayload) assignmentAdvance
    (fun x => x.1.2.2)

/-- Allocation is part of the executable: first compute the mixed-radix
weights by repeated multiplication, then append one zero per cell. -/
abbrev WeightState := Nat × Nat × Nat × List Nat
abbrev FillState := Nat × List Nat × TableData
abbrev AllocationState := WeightState ⊕ FillState

def alloc : Stepped ContractInput Buffers where
  σ := AllocationState
  init x := .inl (cap x,axis x,cap x+1,[])
  step s := match s with
    | .inl (c,n,k,ws) => if n=0 then .inr (k,ws,[]) else .inl (c,n-1,(c+2)*k,k::ws)
    | .inr (n,ws,z) => if n=0 then s else .inr (n-1,ws,0::z)
  out s := match s with
    | .inl _ => none
    | .inr (n,ws,z) => if n=0 then some (ws,z) else none

/-- Exact allocation run from the fill phase. Space is bounded explicitly
by the largest remaining-counter encoding plus the final zero table. -/
theorem fill_reaches (n : Nat) (ws : List Nat) (z : TableData) :
    ∃ S, alloc.Reaches S (ws,List.replicate n 0 ++ z) (.inr (n,ws,z)) n := by
  induction n generalizing z with
  | zero => exact ⟨size ((Sum.inr (0,ws,z)) : AllocationState),.halt rfl le_rfl⟩
  | succ n ih =>
    obtain ⟨S,h⟩ := ih (0::z)
    have hrep : List.replicate n (0 : Int) ++ 0::z = List.replicate (n+1) 0 ++ z := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hrep] at h
    let Q := max S (size ((Sum.inr (n+1,ws,z)) : AllocationState))
    refine ⟨Q,.step rfl (le_max_right _ _) ?_⟩
    exact h.mono le_rfl (le_max_left _ _)

/-- The weights phase computes precisely the original radixWeights list;
no huge power or zero vector is allocated by init. -/
theorem weight_reaches (c n a : Nat) :
    ∃ S, alloc.Reaches S (radixWeights c (a+n),List.replicate (cells c (a+n)) 0)
      (.inl (c,n,cells c a,radixWeights c a)) (n+1+cells c (a+n)) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨S,h⟩ := fill_reaches (cells c a) (radixWeights c a) []
    simp only [List.append_nil] at h
    let Q := max S (size ((Sum.inl (c,0,cells c a,radixWeights c a)) : AllocationState))
    refine ⟨Q,?_⟩
    simp only [Nat.add_zero,Nat.zero_add]
    have hh := h.mono le_rfl (le_max_left S (size ((Sum.inl (c,0,cells c a,radixWeights c a)) : AllocationState)))
    have hstep : alloc.Reaches Q _ (.inl (c,0,cells c a,radixWeights c a)) (cells c a+1) :=
      .step rfl (le_max_right _ _) hh
    exact hstep.mono (by omega) le_rfl
  | succ n ih =>
    obtain ⟨S,h⟩ := ih (a+1)
    rw [show a+1+n = a+(n+1) by omega] at h
    let Q := max S (size ((Sum.inl (c,n+1,cells c a,radixWeights c a)) : AllocationState))
    refine ⟨Q,?_⟩
    have hh := h.mono le_rfl (le_max_left S (size ((Sum.inl (c,n+1,cells c a,radixWeights c a)) : AllocationState)))
    have hstep : alloc.Reaches Q _ (.inl (c,n+1,cells c a,radixWeights c a))
        (n+1+cells c (a+(n+1))+1) := .step rfl (le_max_right _ _) hh
    exact hstep.mono (by omega) le_rfl

theorem alloc_runs (x : ContractInput) : ∃ S, alloc.Runs x (axis x+1+cells (cap x) (axis x)) S
    (radixWeights (cap x) (axis x),(zeroArray (cap x) (axis x)).toList) := by
  obtain ⟨S,h⟩ := weight_reaches (cap x) (axis x) 0
  refine ⟨S,?_⟩
  simpa [alloc,Stepped.Runs,zeroArray,radixWeights,cells] using h

/-- The color fold consumes each cluster result through the already
certified list convolution, rather than the sparse reference. -/
def colorStart (x : ColorInput) : Option ClusterInput :=
  PolyTContextLoop.startWith (fun x => axisStart (colors x)) x

def colorNext (p : ClusterInput) : Option ClusterInput :=
  PolyTContextLoop.nextWith (fun x i => axisNext (colors x) i) p

def colorAdvance (z : TableData) (p : ClusterInput) (v : TableData) : TableData :=
  (tableAlgebra p.1).mul z v

def colorInitial (x : ColorInput) : TableData := (tableAlgebra x).constant (scheme x.1).width 1

def colorTable : Stepped ColorInput TableData :=
  foldWhile colorStart colorNext cluster colorAdvance colorInitial

def readout (p : ColorInput × TableData) : Int :=
  (PolyTDenseReadout.ownedSuffix (cap p.1.1) p.2 ⟨0,0⟩).value

def afterAlloc : Stepped ColorInput Int := bind colorTable (ofFun readout)
def machine : Contraction := bind alloc afterAlloc

/- The finite bounds below are proof witnesses. They do not allocate an
orbit or prefix list in the executable, nor claim uniform asymptotics. -/
private theorem finiteBound {α : Type} (f : α → Nat) (xs : List α) :
    ∃ B, ∀ x ∈ xs, f x ≤ B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨max (f x) B,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact (h y hy).trans (le_max_right _ _)

private theorem prefixBound {α β : Type} [HasSize β] (f : β → α → β)
    (xs : List α) (z : β) : ∃ B, ∀ l, l <+: xs → size (l.foldl f z) ≤ B := by
  induction xs generalizing z with
  | nil =>
    refine ⟨size z,?_⟩
    intro l hl
    have h : l = [] := by simpa using hl
    subst l
    exact le_rfl
  | cons x xs ih =>
    obtain ⟨B,h⟩ := ih (f z x)
    refine ⟨max (size z) B,?_⟩
    intro l hl
    cases l with
    | nil => exact le_max_left _ _
    | cons y ys =>
      have he : y = x := by
        obtain ⟨t,ht⟩ := hl
        exact (List.cons.inj (by simpa only [List.cons_append] using ht)).1
      subst y
      exact (h ys ((List.prefix_cons_inj x).mp hl)).trans (le_max_right _ _)

private theorem finiteRuns {α β : Type} (M : Stepped α β) (xs : List α) (v : α → β)
    (h : ∀ x ∈ xs, ∃ T S, M.Runs x T S (v x)) :
    ∃ T S, ∀ x ∈ xs, M.Runs x T S (v x) := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons x xs ih =>
    obtain ⟨T,S,hx⟩ := h x (by simp)
    obtain ⟨U,V,hs⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max T U,max S V,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.mono (le_max_left _ _) (le_max_left _ _)
    · exact (hs y hy).mono (le_max_right _ _) (le_max_right _ _)

private theorem allMasks (n c : Nat) (h : n ≤ c) : boundedWeightMasks n c = GIR.RobustRetrieval.words n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hc : c ≠ 0 := by omega
    simp [boundedWeightMasks,GIR.RobustRetrieval.words,hc,ih c (by omega),ih (c-1) (by omega)]

private theorem optionFold {α β γ : Type} (p : α → Option β) (f : γ → β → γ)
    (xs : List α) (z : γ) :
    xs.foldl (fun a x => (p x).elim a (f a)) z = (xs.filterMap p).foldl f z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.filterMap_cons]
    cases h : p x <;> simp [h,ih]

/-- The actual assignment cursor executes exactly the existing cluster fold.
This first theorem supplies finite execution, not the final bit-cost bound. -/
theorem cluster_runs (x : ClusterInput) : ∃ T S, cluster.Runs x T S
    (clusterWith (tableAlgebra x.1) (scheme x.1.1) (eta x.1.1) (gamma x.1.1)
      (axis x.1.1) x.2 (selected x.1.1)) := by
  obtain ⟨xs,hl,ho,hp,hsize⟩ := mask_orbit (vars x).length (vars x).length
  let ys := xs.map (fun c => (x,c))
  have ho' : Orbit assignmentNext (assignmentStart x) ys := PolyTContextLoop.orbit_context x (fun (_ : ClusterInput) c => maskNextOption c) ho
  obtain ⟨X,hX⟩ := finiteBound size ys
  obtain ⟨S,hS⟩ := finiteBound (fun y : AssignmentCursor => max (size y) (size (assignmentPayload y))+1) ys
  obtain ⟨B,hB⟩ := prefixBound (fun a y => assignmentAdvance a y (assignmentPayload y)) ys x.1.2.2
  have hr := foldWhile_runs (M:=ofFun assignmentPayload) (g:=assignmentAdvance) (c₀:=fun x => x.1.2.2)
    ho' (fun _ => 1) assignmentPayload X B S
    (fun y hy => (ofFun_runs assignmentPayload y).mono le_rfl (hS y hy)) hX hB
  have he : ys.foldl (fun a y => assignmentAdvance a y (assignmentPayload y)) x.1.2.2 =
      clusterWith (tableAlgebra x.1) (scheme x.1.1) (eta x.1.1) (gamma x.1.1)
        (axis x.1.1) x.2 (selected x.1.1) := by
    simp only [ys,List.foldl_map,assignmentAdvance,assignmentPayload]
    rw [optionFold,hp,allMasks _ _ le_rfl]
    rfl
  rw [he] at hr
  exact ⟨_,_,hr⟩

def clusterValue (x : ClusterInput) : TableData :=
  clusterWith (tableAlgebra x.1) (scheme x.1.1) (eta x.1.1) (gamma x.1.1)
    (axis x.1.1) x.2 (selected x.1.1)

def arrayCluster (x : ClusterInput) : Array Int :=
  schemeClusterDense (scheme x.1.1) (eta x.1.1) (gamma x.1.1)
    (axis x.1.1) (cap x.1.1) x.2 (selected x.1.1)

def BuffersOK (x : ColorInput) : Prop :=
  x.2.1 = radixWeights (cap x.1) (axis x.1) ∧ x.2.2 = (zeroArray (cap x.1) (axis x.1)).toList

theorem cluster_related (x : ClusterInput) (h : BuffersOK x.1) :
    Related (cap x.1.1) (axis x.1.1) (clusterValue x) (arrayCluster x) := by
  exact clusterWith_related (algebra_related _ _ _ _ h.1 h.2) _ _ _ _ _ _

theorem colorTable_runs (x : ColorInput) (h : BuffersOK x) : ∃ T S,
    colorTable.Runs x T S
      (schemeContractTable (scheme x.1) (eta x.1) (gamma x.1) (axis x.1) (cap x.1) x.1.2).toList := by
  let ys := (List.range (colors x)).map (fun i => (x,i))
  have ho : Orbit colorNext (colorStart x) ys := PolyTContextLoop.orbit_context x (fun x i => axisNext (colors x) i) (axis_orbit (colors x))
  obtain ⟨X,hX⟩ := finiteBound size ys
  obtain ⟨T,S,hS⟩ := finiteRuns cluster ys clusterValue (fun y _ => cluster_runs y)
  obtain ⟨B,hB⟩ := prefixBound (fun z y => colorAdvance z y (clusterValue y)) ys (colorInitial x)
  have hr := foldWhile_runs (M:=cluster) (g:=colorAdvance) (c₀:=colorInitial) ho
    (fun _ => T) clusterValue X B S hS hX hB
  have hi := (algebra_related (cap x.1) (axis x.1) x.2.1 x.2.2 h.1 h.2).constant (scheme x.1).width 1
  have hf : Related (cap x.1) (axis x.1)
      ((List.range (colors x)).foldl (fun z i => colorAdvance z (x,i) (clusterValue (x,i))) (colorInitial x))
      ((List.range (colors x)).foldl (fun z i => scatter (cap x.1) (axis x.1) z (arrayCluster (x,i)))
        (scalarArray (cap x.1) (axis x.1) (scheme x.1).width 1)) := by
    apply GIR.foldl_related (Related (cap x.1) (axis x.1)) _ _ _ _ _ hi
    intro z w i _ hz
    exact (algebra_related (cap x.1) (axis x.1) x.2.1 x.2.2 h.1 h.2).mul _ _ _ _ hz (cluster_related (x,i) h)
  have he : ys.foldl (fun z y => colorAdvance z y (clusterValue y)) (colorInitial x) =
      (schemeContractTable (scheme x.1) (eta x.1) (gamma x.1) (axis x.1) (cap x.1) x.1.2).toList := by
    simpa only [ys,List.foldl_map,colors,schemeContractTable,arrayCluster,selected] using hf.1
  rw [he] at hr
  exact ⟨_,_,hr⟩

/-- One concrete contraction, on the exact prepared data produced by
preparation. The result is the original signed owned coefficient sum.
No contraction function or cluster table is a premise. -/
theorem contraction_returns_owned_sum (p : Prepared) (c : Nat) (e g : List Nat) (i : Nat) (m : Mask)
    (hn : p.keys.Nodup) (hk : ∀ u ∈ p.keys, weight u ≤ p.d) :
    let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
    ∃ T S, machine.Runs x T S (specification p c x) := by
  dsimp only
  let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
  let y : ColorInput := (x,(radixWeights c i,(zeroArray c i).toList))
  obtain ⟨S,hA⟩ := alloc_runs x
  have hy : BuffersOK y := ⟨rfl,rfl⟩
  obtain ⟨T,V,hC⟩ := colorTable_runs y hy
  let a := schemeContractTable (scheme x) (eta x) (gamma x) i c m
  have hC' : colorTable.Runs y T V a.toList := hC
  have hread := ofFun_runs readout (y,a.toList)
  have hr := bind_runs hC' hread
  have hval : readout (y,a.toList) = specification p c x := by
    have he : scheme x = preparedView p := by
      unfold scheme prepared x
      simp only [decodePrepared_encode]
      exact scanView_eq p hn hk
    change (PolyTDenseReadout.ownedSuffix c a.toList ⟨0,0⟩).value = _
    have h := PolyTDenseReadout.ownedSuffix_contract_value (scheme x) (eta x) (gamma x) i c m ⟨0,0⟩
    change (PolyTDenseReadout.ownedSuffix c a.toList ⟨0,0⟩).value = _ at h
    rw [h]
    simp [SignedTotals.value,specification,eta,gamma,he,x]
  rw [hval] at hr
  exact ⟨_,_,bind_runs hA hr⟩

#print axioms decodePrepared_encode
#print axioms scanView_eq
#print axioms alloc_runs
#print axioms cluster_runs
#print axioms colorTable_runs
#print axioms contraction_returns_owned_sum
end GIR.Complexity.PolyTContractionRun
