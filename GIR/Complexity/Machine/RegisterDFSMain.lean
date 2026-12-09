import GIR.Complexity.Machine.RegisterDFSOccurrence

/-! Complete raw-input controller with arbitrary fixed register capacity
R >= 80. The same semantic frontier history and every-prefix space
bound are preserved. In addition to the native producer's own costs,
four calls per visit, two calls per leaf, and four setup/export calls
are charged explicitly. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSRefinement
open ScheduledDFS (rawInputWord outerSpace)

variable {R : Nat}

def command (hR : 80 ≤ R) (producer : Code R) : Code R :=
  rawCommand hR (occurrenceLeaf hR producer)

def program (hR : 80 ≤ R) (producer : Code R) := compiled (command hR producer) 256 256

def initialState (R : Nat) {n : Nat} (F : RawCNF n) : Data R :=
  ⟨fun _ => false, fun i => if i = 256 then rawInputWord F else []⟩

def runtimeBound {n : Nat} (F : RawCNF n) (K visits thresholdLength producerTime bound : Nat) : Nat :=
  RawInputDFS.preparationTime F + K*(n+5)^3 +
    (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      (8 * SparseCountProgram.formulaBound n 3 + 16 +
        (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
          thresholdLength (leafTime n producerTime bound) bound + 1) + 1) +
        (2 * bound + 7 * (n + 1) + 11))) + 5

/-- The single canonical raw input word supplies the actual header,
parameters, reducer input, and DFS state. The halted trace is for a
fixed instruction table, not a separate proof-only count computation. -/
theorem execution (hR : 80 ≤ R) :
    ∃ K : Nat, ∀ n (F : RawCNF n) (producer : Code R) (producerTime bound : Nat),
      (∀ C ∈ F, C.length ≤ 3) →
      (rawInputWord F).length + RawInputDFS.preparationTime F + K*(n+5)^3 +
        3300*((SparseCountProgram.encodeBody F).length+1)^2 +
        8*SparseCountProgram.formulaBound n 3+16 ≤ bound →
      LeafMultiplicity.inputBudget n+LeafMultiplicity.preparationBudget n ≤ bound →
      (∀ M : List Bool, M.length ≤ K*(n+5)^3 →
        outerSpace n F.length M.length ≤ bound) →
      (∀ M : List Bool, BinaryArithmetic.toNat M = scheduleThreshold n →
        M.length ≤ K*(n+5)^3 →
        ReducedContract (n := n) hR M (K*(n+5)^3)
          producer producerTime bound) →
      ∃ (M : List Bool) (visits t : Nat) (e : Data R),
        M.length ≤ K*(n+5)^3 ∧
        t ≤ runtimeBound F K visits M.length producerTime bound ∧
        Trace (program hR producer) t
          ((initialState R F).withPC (some (program hR producer).entry)) (e.withPC none) ∧
        e.stacks 256 = binaryNat (rawCount F) ∧
        (∀ p c, p ≤ t → Trace (program hR producer) p
          ((initialState R F).withPC (some (program hR producer).entry)) c →
          ∀ i, (c.stacks i).length ≤ 1224*bound+7*n+19) ∧
        Transitions 3 (scheduleThreshold n) visits
          ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
          ⟨[], rawCount F⟩ ∧
        (visits : ℝ) ≤
          ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
          (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨K,hK⟩ := raw_execution hR
  refine ⟨K,?_⟩
  intro n F producer producerTime bound hwidth hsetup hprep houter hproducer
  let d := initialState R F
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
      LeafContract (n := n) hR 3 M (K*(n+5)^3) (occurrenceLeaf hR producer)
        (leafTime n producerTime bound) bound :=
    occurrence_leaf_contract hR M (K*(n+5)^3) producer producerTime bound
      (hproducer M hm hl) hprep
  obtain ⟨M,visits,t,e,hml,ht,he,hout,htrace,hsharp⟩ :=
    hK n F (occurrenceLeaf hR producer) d (leafTime n producerTime bound) bound
      hwidth rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hlow
      (by rw [hdBits]; exact hsetup) houter hleaf
  have he' : BoundedEval (command hR producer) t d e (1224*bound+7*n+19) := he
  refine ⟨M,visits,t+1,e,hml,?_,compiled_halt_trace he'.eval 256 256,hout,?_,htrace,hsharp⟩
  · unfold runtimeBound
    omega
  · exact StructuredSpace.compiled_halt_stack_bound he'.eval 256 256 he'.space


/-- Integration chooses one fixed capacity before the input is read.
The 145-register cluster producer fits without spilling. -/
def integrationProgram (producer : Code 256) :=
  program integrationCapacity producer

#print axioms execution
end GIR.Complexity.RegisterDFS
