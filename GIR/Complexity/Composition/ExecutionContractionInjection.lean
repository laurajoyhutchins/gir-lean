import GIR.Complexity.Composition.ExecutionTraversalInjection
import GIR.Complexity.Composition.PolyTContractionRun

/-! Concrete typed event addresses for the contraction allocator and
the complete cluster-assignment cursor, including rejected visits.
The bit work within a typed transition is NOT yet counted here. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped
open PolyTContractionRun PolyTDenseTraversal PolyTTraversal ProducerControl
open PolyTDensePair PolyTContractionTable GIR.Algebra.OwnershipQuotient
set_option maxHeartbeats 1000000

theorem ofFun_exactTrace {α β : Type} [HasSize α] [HasSize β]
    (f : α → β) (a : α) :
    ExactTrace (ofFun f) ((ofFun f).init a) [.inl a] (f a) :=
  .step rfl (.halt rfl)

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
    exact ⟨.inr (n+1,ws,z)::tr,.step rfl ht,by simp [hl]⟩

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
    · simp [hl,Nat.add_comm]
  | succ n ih =>
    obtain ⟨tr,ht,hl⟩ := ih (a+1)
    rw [show a+1+n = a+(n+1) by omega] at ht hl
    refine ⟨.inl (c,n+1,cells c a,radixWeights c a)::tr,?_,?_⟩
    · exact .step rfl ht
    · simp only [List.length_cons,hl]; omega

def allocationValue (x : ContractInput) : Buffers :=
  (radixWeights (cap x) (axis x),List.replicate (cells (cap x) (axis x)) 0)

theorem allocation_exactTrace (x : ContractInput) :
    ∃ tr : List alloc.σ,
      ExactTrace alloc (alloc.init x) tr (allocationValue x) ∧
      tr.length = axis x+1+cells (cap x) (axis x) := by
  simpa [alloc,allocationValue,radixWeights,cells] using
    weights_exactTrace (cap x) (axis x) 0

theorem allocation_traceCode (x : ContractInput) :
    TraceCode alloc x (axis x+1+cells (cap x) (axis x)) := by
  obtain ⟨tr,ht,hl⟩ := allocation_exactTrace x
  exact ⟨tr,_,ht,Fin.cast hl,fun i j h => Fin.ext (congrArg Fin.val h)⟩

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
    rw [List.map_const',List.sum_replicate]
  have hlen : zs.length = (ys.map (fun _ => (2 : Nat))).sum := by
    simpa using hzlen
  rw [hlen,h]
  simp only [ys,List.length_map,hl]
  omega

/-- Explicit structural capacity of color/assignment traversal, using
only the finite color domain and local cluster assignment dimensions. -/
def colorAddressCount (x : ColorInput) : Nat :=
  ((List.range (colors x)).map fun i =>
    4*maskNodeCount (vars (x,i)).length (vars (x,i)).length+1).sum

theorem color_exactTrace (x : ColorInput) :
    ∃ tr : List colorTable.σ, ∃ b : TableData,
      ExactTrace colorTable (colorTable.init x) tr b ∧
      tr.length = colorAddressCount x := by
  classical
  choose tr v hv using cluster_exactTrace
  let ys := (List.range (colors x)).map (fun i => (x,i))
  have ho : Orbit colorNext (colorStart x) ys :=
    PolyTContextLoop.orbit_context x (fun x i => axisNext (colors x) i)
      (axis_orbit (colors x))
  obtain ⟨zs,hz,hl⟩ := foldWhile_exactTrace
    (start:=colorStart) (nxt:=colorNext) (M:=cluster)
    (g:=colorAdvance) (c₀:=colorInitial)
    ho tr v (colorInitial x) (fun y _ => (hv y).1)
  refine ⟨zs,_,hz,?_⟩
  rw [hl]
  simp only [colorAddressCount,ys,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [(hv (x,i)).2]

theorem color_traceCode (x : ColorInput) :
    TraceCode colorTable x (colorAddressCount x) := by
  obtain ⟨tr,b,ht,hl⟩ := color_exactTrace x
  exact ⟨tr,b,ht,Fin.cast hl,fun i j h => Fin.ext (congrArg Fin.val h)⟩

#print axioms allocation_exactTrace
#print axioms allocation_traceCode
#print axioms cluster_exactTrace
#print axioms color_exactTrace
#print axioms color_traceCode
end GIR.Complexity.ExecutionInjection
