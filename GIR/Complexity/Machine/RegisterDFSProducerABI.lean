import GIR.Complexity.Machine.RegisterDFSMain
import GIR.Complexity.Machine.RegisterDFSProducerLayout
import GIR.Complexity.Machine.RegisterDFSLayout

/-! The reduced producer's local finite-machine contract and its
physical relocation into the actual DFS leaf. No preloaded semantic
archives are part of the contract: the only nonempty input stacks
are the words already present at the charged occurrence boundary. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement
open GIR.SAT.Occurrence

def producerSlot {S : Nat} (h : 6 ≤ S) (i : Fin 6) : Fin S :=
  Fin.castLE h i

@[simp] theorem producer_slot0 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 0) = 95 := rfl
@[simp] theorem producer_slot1 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 1) = 66 := rfl
@[simp] theorem producer_slot2 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 2) = 259 := rfl
@[simp] theorem producer_slot3 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 3) = 264 := rfl
@[simp] theorem producer_slot4 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 4) = 267 := rfl
@[simp] theorem producer_slot5 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 5) = 263 := rfl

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

/-- The producer is a fixed actual instruction table, with a complete
halted trace and a space bound on every prefix of that trace. The
three parameter words can be used destructively internally only if
their original representations are restored on return. -/
structure LocalProducerContract {r S l n : Nat} (hS : 6 ≤ S)
    (threshold : List Bool) (parameterBound : Nat)
    (p : Program r S l) (time space : Nat) : Prop where
  execution : ∀ (F : RawCNF n) (a : StructuredProgram.State r S),
    Valid 3 F →
    SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
    LocalProducerReady hS threshold parameterBound F a →
    (∀ i, (a.stacks i).length ≤ space) →
    ∃ t e, t ≤ time ∧
      Trace p t (a.withPC (some p.entry)) (e.withPC none) ∧
      (∀ j q, j ≤ t → Trace p j (a.withPC (some p.entry)) q →
        ∀ i, (q.stacks i).length ≤ space) ∧
      e.stacks (producerSlot hS 5) = binaryNat (LeafMultiplicity.reducedCount F) ∧
      (∀ i ∈ ([producerSlot hS 2,producerSlot hS 3,producerSlot hS 4] : List (Fin S)),
        e.stacks i = a.stacks i)

def localProducer {R r S l : Nat} (p : Program r S l)
    (reg : Fin r ↪ Fin R) (hS : S ≤ 156) : Code R :=
  .call (ProgramLinking.liftProgram p reg (producerStackWindow S hS))

/-- The local finite producer suffices for the global wide-leaf contract.
The marker and all unmapped high ports are framed by the actual relocation
theorem; the three shared parameter words are framed by the local receipt.
The native return instruction is already counted in the supplied trace. -/
theorem reducedContract_of_local {R r S l n : Nat} (hR : 80 ≤ R)
    (hmin : 6 ≤ S) (hmax : S ≤ 156) (threshold : List Bool)
    (parameterBound : Nat) (p : Program r S l) (reg : Fin r ↪ Fin R)
    (time space : Nat)
    (hlocal : LocalProducerContract (n := n) hmin threshold parameterBound p time space) :
    ReducedContract (n := n) hR threshold parameterBound
      (localProducer p reg hmax) time space := by
  constructor
  intro F original d hv hr ht hp hbound
  let ports := producerStackWindow S hmax
  let a := projectState reg ports d
  have hslot (i : Fin S) : a.stacks i = d.stacks (ports i) := rfl
  have hhigh (i : Fin 1220) (hi : 256 ≤ i.val) : d.stacks i = original.stacks i :=
    hp.frame i hi
  have hready : LocalProducerReady hmin threshold parameterBound F a := by
    constructor
    · rw [hslot,show ports (producerSlot hmin 0) = 95 from producer_slot0 hmin hmax]
      exact hp.formula
    · rw [hslot,show ports (producerSlot hmin 1) = 66 from producer_slot1 hmin hmax]
      exact hp.dimension
    · rw [hslot,show ports (producerSlot hmin 2) = 259 from producer_slot2 hmin hmax,
        hhigh 259 (by decide)]
      exact hr.threshold
    · rw [hslot,show ports (producerSlot hmin 3) = 264 from producer_slot3 hmin hmax,
        hhigh 264 (by decide)]
      exact hr.dimension
    · rw [hslot,show ports (producerSlot hmin 4) = 267 from producer_slot4 hmin hmax,
        hhigh 267 (by decide)]
      exact hr.ambient
    · rw [hslot,show ports (producerSlot hmin 3) = 264 from producer_slot3 hmin hmax,
        hhigh 264 (by decide)]
      exact hr.occurrence_length
    · rw [hslot,show ports (producerSlot hmin 4) = 267 from producer_slot4 hmin hmax,
        hhigh 267 (by decide)]
      exact hr.dimension_length
    · rw [hslot,show ports (producerSlot hmin 5) = 263 from producer_slot5 hmin hmax,
        hhigh 263 (by decide)]
      exact hr.leaf_empty
    · intro i hi
      have hval : (ports i).val = i.val+100 := producerPortValue_scratch hi
      have hlow : (ports i).val < 256 := by rw [hval]; have := i.isLt; omega
      rw [hslot]
      apply hp.scratch _ hlow
      all_goals intro he; have he' := congrArg Fin.val he; rw [hval] at he'; omega
  obtain ⟨t,b,htb,htrace,hprefix,hout,hparams⟩ :=
    hlocal.execution F a hv ht hready (fun i => hbound (ports i))
  let e := embedState reg ports d b
  have he : BoundedEval (localProducer p reg hmax) t d e space :=
    bounded_call p reg ports d b htrace hprefix hbound
  refine ⟨t,e,htb,he,?_,?_,?_⟩
  · rw [← show ports (producerSlot hmin 5) = 263 from producer_slot5 hmin hmax]
    exact (embedState_stack reg ports d b ports.injective _).trans hout
  · apply embedState_stack_frame
    rintro ⟨i,hi⟩
    exact producerStackWindow_marker hmax i hi
  · intro i hi hne
    by_cases hex : ∃ j, ports j = i
    · obtain ⟨j,rfl⟩ := hex
      rw [show e.stacks (ports j) = b.stacks j from
        embedState_stack reg ports d b ports.injective j]
      change b.stacks j = a.stacks j
      apply hparams j
      rcases producerStackWindow_range hmax j with hlow | h2 | h3 | h4 | h5
      · omega
      · have hj := ports.injective
          (h2.trans (producer_slot2 hmin hmax).symm)
        simp [hj]
      · have hj := ports.injective
          (h3.trans (producer_slot3 hmin hmax).symm)
        simp [hj]
      · have hj := ports.injective
          (h4.trans (producer_slot4 hmin hmax).symm)
        simp [hj]
      · exact (hne h5).elim
    · exact embedState_stack_frame reg ports d b i hex

/-- The concrete bank capacity selected for producer integration. -/
def integrationProducer {l : Nat} (p : Program 145 109 l) : Code 256 :=
  localProducer p producerRegs (by decide)

theorem integrationReducedContract {l n : Nat} (threshold : List Bool)
    (parameterBound : Nat) (p : Program 145 109 l) (time space : Nat)
    (hlocal : LocalProducerContract (n := n) (by decide : 6 ≤ 109)
      threshold parameterBound p time space) :
    ReducedContract (n := n) integrationCapacity threshold parameterBound
      (integrationProducer p) time space :=
  reducedContract_of_local integrationCapacity (by decide) (by decide)
    threshold parameterBound p producerRegs time space hlocal

#print axioms reducedContract_of_local
#print axioms integrationReducedContract
end GIR.Complexity.RegisterDFS
