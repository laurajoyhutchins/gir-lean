import GIR.Complexity.Composition.ExecutionTraversalInjection
import GIR.Complexity.Composition.PolyTContractionRun

/-! Concrete typed event addresses for the contraction allocator and
the complete cluster-assignment cursor, including rejected visits.
The bit work within a typed transition is NOT yet counted here. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped
open PolyTContractionRun PolyTDenseTraversal PolyTTraversal ProducerControl
open PolyTDensePair PolyTContractionTable GIR.Algebra.OwnershipQuotient

set_option maxHeartbeats 1000000 in
theorem ofFun_exactTrace {α β : Type} [HasSize α] [HasSize β]
    (f : α → β) (a : α) :
    ExactTrace (ofFun f) ((ofFun f).init a) [.inl a] (f a) :=
  .step rfl (.halt rfl)

set_option maxHeartbeats 1000000 in
/-- Count each actual zero-table insertion by its remaining cell index.
This is a direct induction on alloc.step, not a use of alloc_runs. -/
theorem fill_exactTrace (n : Nat) (ws : List Nat) (z : TableData) :
    ∃ tr : List alloc.σ,
      ExactTrace alloc (.inr (n,ws,z)) tr (ws,List.replicate n 0 ++ z) ∧
      tr.length = n := by
  induction n generalizing z with
  | zero => exact ⟨[],.halt rfl,rfl⟩
  | succ n ih =>
    obtain ⟨tr,ht,hl⟩ := ih (0::z)
    have hrep : List.replicate n (0 : Int) ++ 0::z =
        List.replicate (n+1) 0 ++ z := by
      rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [hrep] at ht
    refine ⟨.inr (n+1,ws,z)::tr,.step rfl ht,?_⟩
    change tr.length + 1 = n+1
    omega

set_option maxHeartbeats 1000000 in
/-- One address per radix update, one phase-switch address, and one
address per zero cell. The two phases cannot alias. -/
theorem weights_exactTrace (c n a : Nat) :
    ∃ tr : List alloc.σ,
      ExactTrace alloc (.inl (c,n,cells c a,radixWeights c a)) tr
        (radixWeights c (a+n),List.replicate (cells c (a+n)) 0) ∧
      tr.length = n+1+cells c (a+n) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨tr,ht,hl⟩ := fill_exactTrace (cells c a) (radixWeights c a) []
    simp only [List.append_nil] at ht
    refine ⟨.inl (c,0,cells c a,radixWeights c a)::tr,?_,?_⟩
    · simpa only [Nat.add_zero] using
        (ExactTrace.step (M:=alloc) (s:=.inl (c,0,cells c a,radixWeights c a)) rfl ht)
    · change tr.length + 1 = 1 + cells c a
      omega
  | succ n ih =>
    obtain ⟨tr,ht,hl⟩ := ih (a+1)
    rw [show a+1+n = a+(n+1) by omega] at ht hl
    refine ⟨.inl (c,n+1,cells c a,radixWeights c a)::tr,?_,?_⟩
    · exact .step rfl ht
    · change tr.length + 1 = _
      omega

set_option maxHeartbeats 1000000 in
def allocationValue (x : ContractInput) : Buffers :=
  (radixWeights (cap x) (axis x),List.replicate (cells (cap x) (axis x)) 0)

set_option maxHeartbeats 1000000 in
theorem allocation_exactTrace (x : ContractInput) :
    ∃ tr : List alloc.σ,
      ExactTrace alloc (alloc.init x) tr (allocationValue x) ∧
      tr.length = axis x+1+cells (cap x) (axis x) := by
  simpa [alloc,allocationValue,radixWeights,cells] using
    weights_exactTrace (cap x) (axis x) 0

set_option maxHeartbeats 1000000 in
theorem allocation_traceCode (x : ContractInput) :
    TraceCode alloc x (axis x+1+cells (cap x) (axis x)) := by
  obtain ⟨tr,ht,hl⟩ := allocation_exactTrace x
  exact ⟨tr,_,ht,Fin.cast hl,Fin.cast_injective hl⟩

set_option maxHeartbeats 1000000 in
/-- Each actual cursor occurrence performs a payload inspection and
one accumulator handoff. This includes unsuccessful assignments and
nonleaf traversal events. The payload inspection is one typed event;
the arithmetic inside the handoff still needs a physical address. -/
theorem cluster_exactTrace (x : ClusterInput) :
    ∃ tr : List cluster.σ, ∃ b : TableData,
      ExactTrace cluster (cluster.init x) tr b ∧
      tr.length = 4*maskNodeCount (vars x).length (vars x).length := by
  obtain ⟨xs,hl,ho,_,_⟩ := mask_orbit (vars x).length (vars x).length
  let ys := xs.map (fun c => (x,c))
  have ho' : Orbit assignmentNext (assignmentStart x) ys :=
    PolyTContextLoop.orbit_context x (fun (_ : ClusterInput) c => maskNextOption c) ho
  obtain ⟨zs,hz,hzlen⟩ := foldWhile_exactTrace
    (start:=assignmentStart) (nxt:=assignmentNext)
    (M:=ofFun assignmentPayload) (g:=assignmentAdvance)
    (c₀:=fun x => x.1.2.2) ho'
    (fun y => [.inl y]) assignmentPayload x.1.2.2
    (fun y _ => ofFun_exactTrace assignmentPayload y)
  refine ⟨zs,_,hz,?_⟩
  have h : (ys.map (fun _ => (2 : Nat))).sum = ys.length*2 := by
    rw [List.map_const',List.sum_replicate_nat]
  have hlen : zs.length = (ys.map (fun _ => (2 : Nat))).sum := by
    exact hzlen
  change zs.length = _
  rw [hlen,h]
  simp only [ys,List.length_map,hl]
  omega

set_option maxHeartbeats 1000000 in
/-- Explicit structural capacity of color/assignment traversal, using
only the finite color domain and local cluster assignment dimensions. -/
def colorAddressCount (x : ColorInput) : Nat :=
  ((List.range (colors x)).map fun i =>
    4*maskNodeCount (vars (x,i)).length (vars (x,i)).length+1).sum

set_option maxHeartbeats 1000000 in
theorem color_exactTrace (x : ColorInput) :
    ∃ tr : List colorTable.σ, ∃ b : TableData,
      ExactTrace colorTable (colorTable.init x) tr b ∧
      tr.length = colorAddressCount x := by
  let ys := (List.range (colors x)).map (fun i => (x,i))
  have ho : Orbit colorNext (colorStart x) ys :=
    PolyTContextLoop.orbit_context x (fun x i => axisNext (colors x) i)
      (axis_orbit (colors x))
  let cap : ClusterInput → Nat := fun y =>
    4*maskNodeCount (vars y).length (vars y).length+1
  obtain ⟨zs,r,bs,hz,hl,hblocks⟩ := foldWhile_exactTrace_blocks
    (start:=colorStart) (nxt:=colorNext) (M:=cluster)
    (g:=colorAdvance) (c₀:=colorInitial)
    ho (colorInitial x) (fun y n => n = cap y) (by
      intro y _
      obtain ⟨tr,v,ht,hlen⟩ := cluster_exactTrace y
      exact ⟨tr,v,ht,by simp only [cap,hlen]⟩)
  refine ⟨zs,r,hz,?_⟩
  rw [hl,occurrenceBlocks_eq_map hblocks]
  simp only [colorAddressCount,ys,List.map_map,Function.comp_def,cap]

set_option maxHeartbeats 1000000 in
theorem color_traceCode (x : ColorInput) :
    TraceCode colorTable x (colorAddressCount x) := by
  obtain ⟨tr,b,ht,hl⟩ := color_exactTrace x
  exact ⟨tr,b,ht,Fin.cast hl,Fin.cast_injective hl⟩

#print axioms allocation_exactTrace
#print axioms allocation_traceCode
#print axioms cluster_exactTrace
#print axioms color_exactTrace
#print axioms color_traceCode
set_option maxHeartbeats 1000000 in
/-- Exact composition of two actual typed machines, including the
single transition between phases. -/
theorem bind_trace_right {α β γ : Type} [HasSize α]
    {M : Stepped α β} {N : Stepped (α × β) γ}
    {s : N.σ} {ys : List N.σ} {v : γ}
    (h : ExactTrace N s ys v) :
    ExactTrace (bind M N) (.inr s) (ys.map Sum.inr) v := by
  induction h with
  | halt ho => exact .halt ho
  | step hn _ ih => exact .step hn ih

set_option maxHeartbeats 1000000 in
theorem bind_exactTrace {α β γ : Type} [HasSize α]
    {M : Stepped α β} {N : Stepped (α × β) γ}
    {a : α} {s : M.σ} {xs : List M.σ} {b : β}
    {ys : List N.σ} {v : γ}
    (h : ExactTrace M s xs b) (h' : ExactTrace N (N.init (a,b)) ys v) :
    ∃ zs : List (bind M N).σ,
      ExactTrace (bind M N) (.inl (a,s)) zs v ∧
      zs.length = xs.length+1+ys.length := by
  induction h with
  | @halt s b ho =>
    refine ⟨.inl (a,s) :: ys.map Sum.inr,?_,?_⟩
    swap
    · change (ys.map (Sum.inr : N.σ → (bind M N).σ)).length+1 = 1+ys.length
      rw [List.length_map]
      omega
    apply ExactTrace.step rfl
    change ExactTrace (bind M N)
      (match M.out s with
       | some b => .inr (N.init (a,b))
       | none => .inl (a,M.step s)) (ys.map Sum.inr) v
    rw [ho]
    exact bind_trace_right h'
  | @step s xs b hn ht ih =>
    obtain ⟨zs,hz,hl⟩ := ih h'
    refine ⟨.inl (a,s)::zs,?_,?_⟩
    swap
    · change zs.length+1 = xs.length+1+1+ys.length
      omega
    apply ExactTrace.step rfl
    change ExactTrace (bind M N)
      (match M.out s with
       | some b => .inr (N.init (a,b))
       | none => .inl (a,M.step s)) zs v
    rw [hn]
    exact hz

set_option maxHeartbeats 1000000 in
/-- Radix updates, cell insertions, both bind switches, all color and
assignment visits, and the one typed readout event. -/
def contractionAddressCount (x : ContractInput) : Nat :=
  axis x+1+cells (cap x) (axis x)+1+
    (colorAddressCount (x,allocationValue x)+1+1)

set_option maxHeartbeats 1000000 in
theorem concreteContraction_exactTrace (x : ContractInput) :
    ∃ tr : List PolyTContractionRun.machine.σ, ∃ b : Int,
      ExactTrace PolyTContractionRun.machine
        (PolyTContractionRun.machine.init x) tr b ∧
      tr.length = contractionAddressCount x := by
  obtain ⟨ats,ha,hal⟩ := allocation_exactTrace x
  let y : ColorInput := (x,allocationValue x)
  obtain ⟨cs,c,hc,hcl⟩ := color_exactTrace y
  obtain ⟨rs,hr,hrl⟩ := bind_exactTrace
    (M:=colorTable) (N:=ofFun readout) (a:=y) hc
    (ofFun_exactTrace readout (y,c))
  obtain ⟨zs,hz,hl⟩ := bind_exactTrace
    (M:=alloc) (N:=afterAlloc) (a:=x) ha hr
  refine ⟨zs,_,hz,?_⟩
  change zs.length = contractionAddressCount x
  have hrl' : rs.length = colorAddressCount y + 1 + 1 :=
    hrl.trans (congrArg (fun l => l+1+1) hcl)
  calc
    zs.length = ats.length + 1 + rs.length := hl
    _ = (axis x + 1 + cells (cap x) (axis x)) + 1 + (colorAddressCount y+1+1) :=
      congrArg₂ (fun a r => a+1+r) hal hrl'
    _ = contractionAddressCount x := rfl

set_option maxHeartbeats 1000000 in
theorem concreteContraction_traceCode (x : ContractInput) :
    TraceCode PolyTContractionRun.machine x (contractionAddressCount x) := by
  obtain ⟨tr,b,ht,hl⟩ := concreteContraction_exactTrace x
  exact ⟨tr,b,ht,Fin.cast hl,Fin.cast_injective hl⟩

#print axioms bind_exactTrace
#print axioms concreteContraction_exactTrace
#print axioms concreteContraction_traceCode

end GIR.Complexity.ExecutionInjection
