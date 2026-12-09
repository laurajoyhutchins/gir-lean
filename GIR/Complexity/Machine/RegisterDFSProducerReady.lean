import GIR.Complexity.Machine.RegisterDFSProducerFrame
import GIR.Complexity.Machine.RegisterDFSProjection
import GIR.Complexity.Machine.LeafPreparation

namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence

structure LocalProducerReady {r S n : Nat} (hS : 6 ≤ S)
    (threshold : List Bool) (parameterBound : Nat) (F : RawCNF n)
    (a : StructuredProgram.State r S) : Prop where
  formula : a.stacks (producerSlot hS 0) =
    OccurrenceReductionMachine.encodeFormula (reduce n (LeafMultiplicity.source F)).formula
  occurrence : a.stacks (producerSlot hS 1) =
    List.replicate (2*(reduce n (LeafMultiplicity.source F)).n) true
  thresholdWord : a.stacks (producerSlot hS 2) = threshold
  dimension : BinaryArithmetic.toNat (a.stacks (producerSlot hS 3)) =
    4 * BinaryArithmetic.toNat threshold ^ (3 - 1)
  ambient : BinaryArithmetic.toNat (a.stacks (producerSlot hS 4)) = n
  dimensionWidth : (a.stacks (producerSlot hS 3)).length ≤ parameterBound
  ambientWidth : (a.stacks (producerSlot hS 4)).length ≤ n + 1
  outputEmpty : a.stacks (producerSlot hS 5) = []
  scratch : ∀ i, 6 ≤ i.val → a.stacks i = []


/-- The charged occurrence preparation makes the exact physical producer
input ready. No semantic archive, coefficient, or count is preloaded. -/
theorem producer_ready {R r S n : Nat} (hR : 80 ≤ R)
    (hmin : 6 ≤ S) (hmax : S ≤ 156) (threshold : List Bool)
    (parameterBound : Nat) (F : RawCNF n) (original d : Data R)
    (reg : Fin r ↪ Fin R)
    (hp : LeafMultiplicity.Prepared F (project hR original) (project hR d))
    (hthreshold : original.stacks 259 = threshold)
    (hdimension : BinaryArithmetic.toNat (original.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hambient : BinaryArithmetic.toNat (original.stacks 267) = n)
    (hwidth : (original.stacks 264).length ≤ parameterBound)
    (hambientWidth : (original.stacks 267).length ≤ n+1)
    (hempty : original.stacks 263 = []) :
    LocalProducerReady hmin threshold parameterBound F
      (projectState reg (producerStackWindow S hmax) d) := by
  let ports := producerStackWindow S hmax
  let a := projectState reg ports d
  change LocalProducerReady hmin threshold parameterBound F a
  have hslot (i : Fin S) : a.stacks i = d.stacks (ports i) := rfl
  have hhigh (i : Fin 1220) (hi : 256 ≤ i.val) : d.stacks i = original.stacks i :=
    hp.frame i hi
  constructor
  · rw [hslot,show ports (producerSlot hmin 0) = 95 from producer_slot0 hmin hmax]
    exact hp.formula
  · rw [hslot,show ports (producerSlot hmin 1) = 66 from producer_slot1 hmin hmax]
    exact hp.dimension
  · rw [hslot,show ports (producerSlot hmin 2) = 259 from producer_slot2 hmin hmax,
      hhigh 259 (by decide)]
    exact hthreshold
  · rw [hslot,show ports (producerSlot hmin 3) = 264 from producer_slot3 hmin hmax,
      hhigh 264 (by decide)]
    exact hdimension
  · rw [hslot,show ports (producerSlot hmin 4) = 267 from producer_slot4 hmin hmax,
      hhigh 267 (by decide)]
    exact hambient
  · rw [hslot,show ports (producerSlot hmin 3) = 264 from producer_slot3 hmin hmax,
      hhigh 264 (by decide)]
    exact hwidth
  · rw [hslot,show ports (producerSlot hmin 4) = 267 from producer_slot4 hmin hmax,
      hhigh 267 (by decide)]
    exact hambientWidth
  · rw [hslot,show ports (producerSlot hmin 5) = 263 from producer_slot5 hmin hmax,
      hhigh 263 (by decide)]
    exact hempty
  · intro i hi
    have hval : (ports i).val = i.val+100 := producerPortValue_scratch hi
    have hlow : (ports i).val < 256 := by rw [hval]; have := i.isLt; omega
    rw [hslot]
    apply hp.scratch _ hlow
    all_goals intro he; have he' := congrArg Fin.val he; rw [hval] at he'; omega

/-- A numerical bound for all physical input words. Every other local
stack is empty by the charged producer admission. -/
def producerInputBits {n : Nat} (F : RawCNF n) (threshold : List Bool)
    (parameterBound : Nat) : Nat :=
  (OccurrenceReductionMachine.encodeFormula (reduce n (LeafMultiplicity.source F)).formula).length +
    2*(reduce n (LeafMultiplicity.source F)).n + threshold.length + parameterBound + n+1

/-- The bound is independent of the incoming register values. A fixed
number of local stacks contributes only a constant multiplicative factor. -/
theorem producer_ready_bits {r S n : Nat} {hS : 6 ≤ S}
    {threshold : List Bool} {parameterBound : Nat} {F : RawCNF n}
    {a : StructuredProgram.State r S}
    (h : LocalProducerReady hS threshold parameterBound F a) :
    stackBits a.stacks ≤ S * producerInputBits F threshold parameterBound := by
  have hslot (j : Fin 6) : (a.stacks (producerSlot hS j)).length ≤ producerInputBits F threshold parameterBound := by
    unfold producerInputBits
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj with h0 | h1 | h2 | h3 | h4 | h5
    · rw [h0,h.formula]; omega
    · rw [h1,h.occurrence,List.length_replicate]; omega
    · rw [h2,h.thresholdWord]; omega
    · rw [h3]; have hw := h.dimensionWidth; omega
    · rw [h4]; have hw := h.ambientWidth; omega
    · rw [h5,h.outputEmpty,List.length_nil]; omega
  have hlength (i : Fin S) : (a.stacks i).length ≤ producerInputBits F threshold parameterBound := by
    by_cases hi : 6 ≤ i.val
    · rw [h.scratch i hi, List.length_nil]
      exact Nat.zero_le _
    · let j : Fin 6 := ⟨i.val, by omega⟩
      have he : i = producerSlot hS j := Fin.ext rfl
      rw [he]
      exact hslot j
  unfold stackBits
  calc
    _ ≤ ∑ _i : Fin S, producerInputBits F threshold parameterBound :=
      Finset.sum_le_sum (fun i _ => hlength i)
    _ = _ := by simp

/-- A measured time allowance suffices for a loose every-prefix space
certificate. This is the actual physical trace-growth theorem: one
instruction can allocate at most one new stack bit. -/
theorem producer_prefix_space {r S l n time space : Nat} {hS : 6 ≤ S}
    {threshold : List Bool} {parameterBound : Nat} {F : RawCNF n}
    {a : StructuredProgram.State r S} (p : Program r S l)
    (h : LocalProducerReady hS threshold parameterBound F a)
    (hroom : S * producerInputBits F threshold parameterBound + time ≤ space) :
    ∀ j q, j ≤ time → Trace p j (a.withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ space := by
  intro j q hj hq i
  have hb := producer_ready_bits h
  have hg := trace_dataBits p hq
  change stackBits q.stacks ≤ stackBits a.stacks + j at hg
  have hi : (q.stacks i).length ≤ stackBits q.stacks :=
    Finset.single_le_sum (fun k _ => Nat.zero_le ((q.stacks k).length)) (Finset.mem_univ i)
  omega

#print axioms producer_ready_bits
#print axioms producer_prefix_space

#print axioms producer_ready
end GIR.Complexity.RegisterDFS
