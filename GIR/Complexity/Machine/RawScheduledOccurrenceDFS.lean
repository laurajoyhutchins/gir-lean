import GIR.Complexity.Machine.ParameterBankPlacement
import GIR.Complexity.Machine.LeafMultiplicity

/-! One fixed native raw-input command, composed with the actual occurrence
reduction and multiplicity-restoring leaf. Only the finite reduced producer
contract and resource domination remain premises. -/
namespace GIR.Complexity.RawScheduledOccurrenceDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open ScheduledDFS

def command (producer : Code) : Code :=
  ParameterBankPlacement.rawCommand (LeafMultiplicity.leaf producer)

def program (producer : Code) := compiled (command producer) 256 256

def initialState {n : Nat} (F : RawCNF n) : Data :=
  ⟨fun _ => false, fun i => if i = 256 then rawInputWord F else []⟩

def leafTime (n producerTime bound : Nat) : Nat :=
  LeafMultiplicity.preparationBudget n+(2*bound+3)*LeafMultiplicity.producerScratch.length+
    producerTime+3*(2*bound+3)+13*n+27

def runtimeBound {n : Nat} (F : RawCNF n) (K visits thresholdLength producerTime bound : Nat) : Nat :=
  RawInputDFS.preparationTime F + K*(n+5)^3 +
    (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      (8 * SparseCountProgram.formulaBound n 3 + 16 +
        (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          thresholdLength (leafTime n producerTime bound) bound + 1) + 1) +
        (2 * bound + 7 * (n + 1) + 11))) + 1

/-- The single canonical raw input word supplies the actual header,
parameters, reducer input, and DFS state. The halted trace is for a
fixed instruction table, not a separate proof-only count computation. -/
theorem execution :
    ∃ K : Nat, ∀ n (F : RawCNF n) (producer : Code) (producerTime bound : Nat),
      (∀ C ∈ F, C.length ≤ 3) →
      (rawInputWord F).length + RawInputDFS.preparationTime F + K*(n+5)^3 +
        3300*((SparseCountProgram.encodeBody F).length+1)^2 +
        8*SparseCountProgram.formulaBound n 3+16 ≤ bound →
      LeafMultiplicity.inputBudget n+LeafMultiplicity.preparationBudget n ≤ bound →
      (∀ M : List Bool, M.length ≤ K*(n+5)^3 →
        outerSpace n F.length M.length ≤ bound) →
      (∀ M : List Bool, BinaryArithmetic.toNat M = scheduleThreshold n →
        M.length ≤ K*(n+5)^3 →
        LeafMultiplicity.ReducedContract (n := n) M (K*(n+5)^3)
          producer producerTime bound) →
      ∃ (M : List Bool) (visits t : Nat) (e : Data),
        M.length ≤ K*(n+5)^3 ∧
        t ≤ runtimeBound F K visits M.length producerTime bound ∧
        Trace (program producer) t
          ((initialState F).withPC (some (program producer).entry)) (e.withPC none) ∧
        e.stacks 256 = binaryNat (rawCount F) ∧
        (∀ p c, p ≤ t → Trace (program producer) p
          ((initialState F).withPC (some (program producer).entry)) c →
          ∀ i, (c.stacks i).length ≤ 1224*bound+7*n+19) ∧
        Transitions 3 (scheduleThreshold n) visits
          ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
          ⟨[], rawCount F⟩ ∧
        (visits : ℝ) ≤
          ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
          (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨K,hK⟩ := ParameterBankPlacement.raw_execution
  refine ⟨K,?_⟩
  intro n F producer producerTime bound hwidth hsetup hprep houter hproducer
  let d := initialState F
  have hdBits : stackBits d.stacks = (rawInputWord F).length := by
    classical
    unfold stackBits
    have h (i : Fin 1220) : (d.stacks i).length =
      if i = 256 then (rawInputWord F).length else 0 := by
      by_cases hi : i = 256 <;> simp [d,initialState,hi]
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hlow : ∀ i : Fin 1220, i.val < 256 → d.stacks i = [] := by
    intro i hi
    have hn : i ≠ 256 := by intro h; subst i; omega
    simp [d,initialState,hn]
  have hleaf (M : List Bool) (hm : BinaryArithmetic.toNat M = scheduleThreshold n)
      (hl : M.length ≤ K*(n+5)^3) :
      LeafContract (n := n) 3 M (K*(n+5)^3) (LeafMultiplicity.leaf producer)
        (leafTime n producerTime bound) bound :=
    LeafMultiplicity.leaf_contract_of_budget M (K*(n+5)^3) producer producerTime bound
      (hproducer M hm hl) hprep
  obtain ⟨M,visits,t,e,hml,ht,he,hout,htrace,hsharp⟩ :=
    hK n F (LeafMultiplicity.leaf producer) d (leafTime n producerTime bound) bound
      hwidth rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlow
      (by rw [hdBits]; exact hsetup) houter hleaf
  have he' : BoundedEval (command producer) t d e (1224*bound+7*n+19) := he
  refine ⟨M,visits,t+1,e,hml,?_,compiled_halt_trace he'.eval 256 256,hout,?_,htrace,hsharp⟩
  · unfold runtimeBound
    omega
  · exact StructuredSpace.compiled_halt_stack_bound he'.eval 256 256 he'.space

#print axioms execution
end GIR.Complexity.RawScheduledOccurrenceDFS
