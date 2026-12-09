import GIR.Complexity.Machine.RegisterDFSMain
import GIR.Complexity.Machine.RegisterDFSProducerReady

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
    ∃ (t : Nat) (e : StructuredProgram.State r S), t ≤ time ∧
      Trace p t (a.withPC (some p.entry)) (e.withPC none) ∧
      (∀ j q, j ≤ t → Trace p j (a.withPC (some p.entry)) q →
        ∀ i, (q.stacks i).length ≤ space) ∧
      e.stacks (producerSlot hS 5) = binaryNat (LeafMultiplicity.reducedCount F) ∧
      (∀ i ∈ ([producerSlot hS 2,producerSlot hS 3,producerSlot hS 4] : List (Fin S)),
        e.stacks i = a.stacks i)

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
  have hready : LocalProducerReady hmin threshold parameterBound F a :=
    producer_ready hR hmin hmax threshold parameterBound F original d reg hp
      hr.threshold hr.dimension hr.ambient hr.occurrence_length hr.dimension_length hr.leaf_empty
  obtain ⟨t,b,htb,htrace,hprefix,hout,hparams⟩ :=
    hlocal.execution F a hv ht hready (fun i => hbound (ports i))
  obtain ⟨e,he,heout,hemarker,heframe,_⟩ :=
    producer_call_frame hmin hmax p reg d b (binaryNat (LeafMultiplicity.reducedCount F))
      htrace hprefix hbound hout hparams
  exact ⟨t,e,htb,he,heout,hemarker,heframe⟩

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
