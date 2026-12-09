import GIR.Complexity.Machine.LeafCopy
import GIR.Complexity.Machine.LeafCleanup
import GIR.Complexity.Machine.MeasuredMultiplicity
import GIR.SAT.Sparsification.RawModelCount
import GIR.SAT.Sparsification.RawInputValidity
import GIR.CNF.Semantics

/-! Physical restoration after the reduced count has been computed. -/
namespace GIR.Complexity.LeafMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence
open GIR.Complexity.RegisterDFS (BoundedEval bounded_call)
open GIR.Complexity.LeafCleanup (clearPorts clearPorts_eval)

private abbrev Data := RegisterDFS.Data 80
private abbrev Code := RegisterDFS.Code 80
private def registers (r : Nat) (hr : r ≤ 80) : Fin r ↪ Fin 80 := Fin.castLEEmb hr

def source {n : Nat} (F : RawCNF n) : GIR.CNF.Formula :=
  GIR.SAT.Sparsification.toGIR F

def reducedCount {n : Nat} (F : RawCNF n) : Nat :=
  GIR.CNF.modelCount (reduce n (source F)).n (reduce n (source F)).formula

/-- This is a specification equality, not evaluation of the reference
enumerator by any machine command. -/
theorem restored_count {n : Nat} (F : RawCNF n) (hv : ∀ C ∈ F, C.length ≤ 3) :
    2^(reduce n (source F)).unused * reducedCount F = rawCount F := by
  rw [GIR.SAT.Sparsification.rawCount_eq_listModelCount]
  exact (occurrence_count_preserving n (source F)
    (GIR.SAT.Sparsification.toGIR_validInput F hv)).symm

theorem reduced_count_width {n : Nat} (F : RawCNF n) :
    (binaryNat (reducedCount F)).length ≤ (reduce n (source F)).n+1 := by
  apply binaryNat_length_le
  unfold reducedCount GIR.CNF.modelCount
  rw [← GIR.SAT.Occurrence.words_length (reduce n (source F)).n]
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

structure Restored {n : Nat} (F : RawCNF n) (d e : Data) : Prop where
  count : e.stacks 263 = binaryNat (rawCount F)
  scratch : e.stacks 30 = []
  persistent : ∀ i, i ∈ ([256,257,258,259,260,261,262,264,266,267] : List (Fin 1220)) →
    e.stacks i = d.stacks i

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
      BoundedEval command t d e bound ∧ Restored F d e := by
  obtain ⟨tc,htc,a,ha,hclear,hframe,habound⟩ :=
    clearPorts_eval clearPortsList d bound hbound
  have hca : BoundedEval clearScratch tc d a bound :=
    ⟨ha,LeafCleanup.clearPorts_space clearPortsList ha hbound⟩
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
  change b.stacks 96 = a.stacks 258 at hb96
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
    simp only [stackBits,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
    change (p.stacks 0).length + ((p.stacks 1).length + (p.stacks 2).length) ≤ _
    rw [hp0,hp1,hp2]
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega
  have hlocal : ∀ j c, j ≤ u+1 →
      Trace restoreProgram j (p.withPC (some restoreProgram.entry)) c →
      ∀ i, (c.stacks i).length ≤ bound := by
    intro j c hj hc i
    exact (StructuredSpace.local_stack_bound restoreProgram hbits j c hj hc i).trans (by omega)
  let e := embedState reg restorePorts b q
  have he : BoundedEval restore (u+1) b e bound :=
    bounded_call restoreProgram reg restorePorts b q ht hlocal hb.final_bound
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


#print axioms restored_count
#print axioms reduced_count_width
#print axioms execution
end GIR.Complexity.LeafMultiplicity
