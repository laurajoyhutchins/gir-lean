import GIR.Complexity.Machine.LeafReduction
import GIR.Complexity.Asymptotics.LeafBudgetArithmetic

/-! Count the reduced physical formula, then restore unused-variable
multiplicity on the actual native leaf output port. The reduced-count
command remains the sole producer/consumer integration premise. -/
namespace GIR.Complexity.LeafMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open GIR.SAT.Occurrence

def source {n : Nat} (F : RawCNF n) : GIR.CNF.Formula :=
  GIR.SAT.Sparsification.toGIR F

def reducedCount {n : Nat} (F : RawCNF n) : Nat :=
  GIR.CNF.modelCount (reduce n (source F)).n (reduce n (source F)).formula

/-- This is a specification equality, not evaluation of the reference
enumerator by any machine command. -/
theorem restored_count {n : Nat} (F : RawCNF n) (hv : ∀ C ∈ F, C.length ≤ 3) :
    2^(reduce n (source F)).unused * reducedCount F = rawCount F := by
  rw [GIR.SAT.Sparsification.rawCount_eq_listModelCount]
  exact (oracle_eq_unusedFactor_mul_reducedOracle n (source F)
    (GIR.SAT.Sparsification.toGIR_validInput F hv)).symm

theorem reduced_count_width {n : Nat} (F : RawCNF n) :
    (binaryNat (reducedCount F)).length ≤ (reduce n (source F)).n+1 := by
  apply binaryNat_length_le
  unfold reducedCount GIR.CNF.modelCount
  rw [← words_length (reduce n (source F)).n]
  exact List.length_filter_le _ _

def clearPortsList : List (Fin 1220) := [30,63,96]
def clearScratch : Code := clearPorts clearPortsList

def copyPorts : Fin 3 ↪ Fin 1220 where
  toFun := ![258,96,63]
  inj' := by decide

def restorePorts : Fin 3 ↪ Fin 1220 where
  toFun := ![96,86,263]
  inj' := by decide

def restoreProgram := compiled MeasuredMultiplicity.command 0 2

def restore : Code := .call (ProgramLinking.liftProgram restoreProgram
  (registers 4 (by decide)) restorePorts)

def command : Code :=
  .seq clearScratch (.seq (LeafReduction.copyAt copyPorts) restore)

/-- A reduced count is already on the native leaf port. Physical header
copy and marker cancellation now restore the count without modifying
the original header or any other persistent port. -/
theorem execution {n : Nat} (F : RawCNF n) (d : Data) (bound : Nat)
    (hv : ∀ C ∈ F, C.length ≤ 3)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hmarkers : d.stacks 86 = UnusedHeaderBoundary.markers n (source F)++[false])
    (hcount : d.stacks 263 = binaryNat (reducedCount F))
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : 8*n+(reduce n (source F)).n+20 ≤ bound) :
    ∃ t e, t ≤ 3*(2*bound+3)+13*n+27 ∧
      BoundedEval command t d e bound ∧ LeafDone F d e := by
  obtain ⟨tc,htc,a,ha,hclear,hframe,habound⟩ :=
    clearPorts_eval clearPortsList d bound hbound
  have hca : BoundedEval clearScratch tc d a bound :=
    ⟨ha,SparseDFSResource.clearPorts_space clearPortsList ha hbound⟩
  have ha258 : a.stacks 258 = Encoding.encodeNat n :=
    (hframe 258 (by decide)).trans hheader
  have hcopyroom : 8*(a.stacks 258).length+5 ≤ bound := by
    rw [ha258,Encoding.length_encodeNat]
    omega
  obtain ⟨b,hb,hb96,hbf⟩ :=
    LeafReduction.copyAt_execution copyPorts a bound (hclear 96 (by decide))
      (hclear 63 (by decide)) habound hcopyroom
  let reg := registers 4 (by decide)
  let p := projectState reg restorePorts b
  have hp0 : p.stacks 0 = List.replicate n true ++ false :: [] := by
    rw [show p.stacks 0 = b.stacks 96 from rfl,hb96,ha258]
    rfl
  have hp1 : p.stacks 1 = UnusedHeaderBoundary.markers n (source F) ++ false :: [] :=
    (hbf 86 (by decide)).trans ((hframe 86 (by decide)).trans hmarkers)
  have hp2 : p.stacks 2 = binaryNat (reducedCount F) :=
    (hbf 263 (by decide)).trans ((hframe 263 (by decide)).trans hcount)
  have hvalid : validInput n (source F) = true :=
    GIR.SAT.Sparsification.toGIR_validInput F hv
  obtain ⟨u,q,hu,hq,hq0,hq1,hq2⟩ :=
    MeasuredMultiplicity.execution n (source F) (reducedCount F) p [] [] hvalid hp0 hp1 hp2
  have ht := compiled_halt_trace hq 0 2
  have hpart := UnusedHeaderBoundary.markers_partition n (source F) hvalid
  have hlen := reduced_count_width F
  have hbits : dataBits (p.withPC (some restoreProgram.entry)) ≤
      2*n+(reduce n (source F)).n+3 := by
    change stackBits p.stacks ≤ _
    simp only [stackBits,Fin.sum_univ_succ,hp0,hp1,hp2,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil]
    omega
  have hlocal : ∀ j c, j ≤ u+1 →
      Trace restoreProgram j (p.withPC (some restoreProgram.entry)) c →
      ∀ i, (c.stacks i).length ≤ bound := by
    intro j c hj hc i
    exact (StructuredSpace.local_stack_bound restoreProgram hbits j c hj hc i).trans (by omega)
  let e := embedState reg restorePorts b q
  have he : BoundedEval restore (u+1) b e bound :=
    LeafReduction.lifted_call restoreProgram reg restorePorts b q ht hlocal hb.final_bound
  refine ⟨tc+(7*(a.stacks 258).length+5+(u+1)),e,?_,
    hca.seq (hb.seq he),?_⟩
  · rw [ha258,Encoding.length_encodeNat]
    simp [clearPortsList] at htc
    omega
  · constructor
    · rw [show e.stacks 263 = q.stacks 2 from
        embedState_stack reg restorePorts b q restorePorts.injective 2,hq2,restored_count F hv]
    · exact (embedState_stack_frame reg restorePorts b q 30 (by decide)).trans
        ((hbf 30 (by decide)).trans (hclear 30 (by decide)))
    · intro i hi
      have hnot : ¬ ∃ j, restorePorts j = i := by
        rintro ⟨j,rfl⟩
        fin_cases j <;> simp [restorePorts] at hi
      have h96 : i ≠ 96 := by intro h; subst i; simp at hi
      have hcl : i ∉ clearPortsList := by
        intro hc
        simp [clearPortsList] at hc
        rcases hc with rfl | rfl | rfl <;> simp at hi
      exact (embedState_stack_frame reg restorePorts b q i hnot).trans
        ((hbf i h96).trans (hframe i hcl))

/-- Clear every low port except the three actual reducer outputs. This
is a charged machine operation, not a proof-state reset. -/
def producerScratch : List (Fin 1220) :=
  lowPorts.filter (fun i => i != 66 && i != 86 && i != 95)

def prepare : Code := .seq LeafReduction.command (clearPorts producerScratch)

structure Prepared {n : Nat} (F : RawCNF n) (original d : Data) : Prop where
  formula : d.stacks 95 = OccurrenceReductionMachine.encodeFormula (reduce n (source F)).formula
  markers : d.stacks 86 = UnusedHeaderBoundary.markers n (source F) ++ [false]
  dimension : d.stacks 66 = List.replicate (2*(reduce n (source F)).n) true
  scratch : ∀ i, i.val < 256 → i ≠ 66 → i ≠ 86 → i ≠ 95 → d.stacks i = []
  frame : ∀ i, 256 ≤ i.val → d.stacks i = original.stacks i

theorem prepare_execution {n : Nat} (F : RawCNF n) (d : Data) (bound : Nat)
    (hbody : d.stacks 265 = SparseCountProgram.encodeBody F)
    (hheader : d.stacks 258 = Encoding.encodeNat n)
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hbound : ∀ i, (d.stacks i).length ≤ bound)
    (hroom : LeafReduction.inputLength F+LeafReduction.allowance F ≤ bound) :
    ∃ t e, t ≤ LeafReduction.allowance F+(2*bound+3)*producerScratch.length ∧
      BoundedEval prepare t d e bound ∧ Prepared F d e := by
  obtain ⟨tr,a,htr,ha,hf,hm,hd,hframe⟩ :=
    LeafReduction.execution F d bound hbody hheader hlow hbound hroom
  obtain ⟨tc,htc,e,he,hclear,hpreserve,_⟩ :=
    clearPorts_eval producerScratch a bound ha.final_bound
  have hc : BoundedEval (clearPorts producerScratch) tc a e bound :=
    ⟨he,SparseDFSResource.clearPorts_space producerScratch he ha.final_bound⟩
  refine ⟨tr+tc,e,by omega,ha.seq hc,?_⟩
  constructor
  · exact (hpreserve 95 (by simp [producerScratch])).trans hf
  · exact (hpreserve 86 (by simp [producerScratch])).trans hm
  · exact (hpreserve 66 (by simp [producerScratch])).trans hd
  · intro i hi h66 h86 h95
    apply hclear
    simp [producerScratch,mem_lowPorts,hi,h66,h86,h95]
  · intro i hi
    have hn : i ∉ producerScratch := by
      intro h
      have hh := (mem_lowPorts i).mp (List.mem_filter.mp h).1
      omega
    exact (hpreserve i hn).trans (hframe i hi)

/-- Explicit contract for the remaining producer/consumer worker:
execute on the actual reduced bytes in ports 95 and 66; retain marker
86 and persistent DFS ports; place the canonical reduced count on 263.
No cost oracle, host-side serializer or semantic instruction. -/
structure ReducedContract {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (time space : Nat) : Prop where
  execution : ∀ (F : RawCNF n) (original d : Data),
    Valid 3 F → LeafReady 3 threshold parameterBound F original →
    SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
    Prepared F original d → (∀ i, (d.stacks i).length ≤ space) →
    ∃ t e, t ≤ time ∧ BoundedEval producer t d e space ∧
      e.stacks 263 = binaryNat (reducedCount F) ∧
      e.stacks 86 = d.stacks 86 ∧
      (∀ i, 256 ≤ i.val → i ≠ 263 → e.stacks i = d.stacks i)

def leaf (producer : Code) : Code := .seq prepare (.seq producer command)

/-- Once the actual reduced producer is supplied, the native DFS
LeafContract follows. The terminal resource premises apply to the
same physical input selected by the DFS, not a separate traversal. -/
theorem leaf_contract {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (producerTime prepTime space : Nat)
    (hproducer : ReducedContract (n := n) threshold parameterBound producer producerTime space)
    (hroom : ∀ F : RawCNF n, Valid 3 F →
      SparsePriority.select (ExecCNF.formulaSet F) (BinaryArithmetic.toNat threshold) = none →
      LeafReduction.inputLength F+LeafReduction.allowance F ≤ space ∧
      LeafReduction.allowance F ≤ prepTime ∧
      8*n+(reduce n (source F)).n+20 ≤ space) :
    LeafContract (n := n) 3 threshold parameterBound (leaf producer)
      (prepTime+(2*space+3)*producerScratch.length+producerTime+
        3*(2*space+3)+13*n+27) space := by
  constructor
  intro F d hv hr ht hbound
  obtain ⟨hsize,hprep,hrestore⟩ := hroom F hv ht
  obtain ⟨tp,a,htp,hp,hpa⟩ := prepare_execution F d space
    hr.current hr.header hr.low_empty hbound hsize
  obtain ⟨tc,b,htc,hc,hcount,hm,hframe⟩ :=
    hproducer.execution F d a hv hr ht hpa hp.final_bound
  have hbheader : b.stacks 258 = Encoding.encodeNat n :=
    (hframe 258 (by decide) (by decide)).trans ((hpa.frame 258 (by decide)).trans hr.header)
  obtain ⟨tm,e,htm,he,hdone⟩ := execution F b space hv.width hbheader
    (hm.trans hpa.markers) hcount hc.final_bound hrestore
  refine ⟨tp+(tc+tm),by omega,e,hp.seq (hc.seq he),?_⟩
  constructor
  · exact hdone.count
  · exact hdone.scratch
  · intro i hi
    have hhigh : 256 ≤ i.val := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne : i ≠ 263 := by intro h; subst i; simp at hi
    exact (hdone.persistent i hi).trans ((hframe i hhigh hne).trans (hpa.frame i hhigh))

/-- A single width-three bound suffices for every normalized leaf,
without enumerating those leaves or relying on terminal density for
the polynomial-time preparation itself. -/
def inputBudget (n : Nat) : Nat := n+1+SparseCountProgram.formulaBound n 3
def preparationBudget (n : Nat) : Nat := LeafBudgetArithmetic.reductionCost (inputBudget n)

theorem normalized_input_bound {n : Nat} (F : RawCNF n) (hv : Valid 3 F) :
    LeafReduction.inputLength F ≤ inputBudget n ∧ (reduce n (source F)).n ≤ inputBudget n := by
  have hb := SparseCountProgram.encodeBody_length_le F 3 hv.literal_nodup
    hv.clause_nodup (formulaSet_width_le F hv.width)
  have hm := OccurrenceProducer.rawBody_counts_le F
  rw [← LeafReduction.rawBody_eq F] at hm
  have hdim : (reduce n (source F)).n = F.flatten.length := by
    simp [reduce,source,GIR.SAT.Sparsification.toGIR,List.length_flatten,List.map_map,Function.comp_def]
  rw [hdim]
  unfold LeafReduction.inputLength inputBudget
  rw [Encoding.length_encodeNat]
  omega

theorem leaf_contract_of_budget {n : Nat} (threshold : List Bool) (parameterBound : Nat)
    (producer : Code) (producerTime space : Nat)
    (hproducer : ReducedContract (n := n) threshold parameterBound producer producerTime space)
    (hspace : inputBudget n+preparationBudget n ≤ space) :
    LeafContract (n := n) 3 threshold parameterBound (leaf producer)
      (preparationBudget n+(2*space+3)*producerScratch.length+producerTime+
        3*(2*space+3)+13*n+27) space := by
  apply leaf_contract threshold parameterBound producer producerTime (preparationBudget n) space hproducer
  intro F hv _
  obtain ⟨hL,hm⟩ := normalized_input_bound F hv
  have hn : n ≤ inputBudget n := by unfold inputBudget; omega
  exact LeafBudgetArithmetic.preparation_room hn hL hm hspace

#print axioms normalized_input_bound
#print axioms leaf_contract_of_budget
#print axioms restored_count
#print axioms reduced_count_width
#print axioms execution
#print axioms prepare_execution
#print axioms leaf_contract
end GIR.Complexity.LeafMultiplicity
