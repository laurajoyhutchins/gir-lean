import GIR.Complexity.Machine.ScheduledDFS
import GIR.Complexity.Machine.AmbientHeader
import GIR.Complexity.Composition.UnusedHeaderBoundary
import GIR.Complexity.Composition.MultiplicityBoundary

/-! Physical composition boundaries for the raw DFS entry and occurrence
multiplicity. All commands are fixed sequences of existing finite programs.
The raw DFS entry still requires the actual threshold and dimension words
and a measured leaf contract. The multiplicity adapter requires the
producer's marker word and the reduced counter's canonical result. -/
namespace GIR.Complexity.RawInputDFS
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls SparseDFSProgram SparseDFSRefinement DFSVisit
open ScheduledDFS

def preparation : Code := .seq loadInput AmbientHeader.command

def preparationTime {n : Nat} (F : RawCNF n) : Nat :=
  7 * (rawInputWord F).length + 4*n + 11 + AmbientHeader.timeBound n

/-- The external input, not a preconstructed raw-body frame, supplies both
ambient ports. Preserve all unrelated ports, including the parameter bank. -/
theorem preparation_execution {n : Nat} (F : RawCNF n) (d : Data)
    (hsource : d.stacks 256 = rawInputWord F)
    (hbody : d.stacks 265 = []) (hheader : d.stacks 258 = [])
    (hambient : d.stacks 267 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = []) :
    ∃ t e, t ≤ preparationTime F ∧ Eval preparation t d e ∧
      e.stacks 265 = SparseCountProgram.encodeBody F ∧
      e.stacks 258 = Encoding.encodeNat n ∧
      BinaryArithmetic.toNat (e.stacks 267) = n ∧
      (e.stacks 267).length ≤ n ∧
      (∀ i, i.val < 256 → e.stacks i = []) ∧
      (∀ i, 256 ≤ i.val → i ≠ 265 → i ≠ 258 → i ≠ 267 →
        e.stacks i = d.stacks i) := by
  obtain ⟨a, ha, habody, haheader, haframe⟩ :=
    loadInput_execution F d hsource (hlow 0 (by decide)) hbody hheader
  obtain ⟨t,e,w,ht,he,hew,hw,hlen,he0,he1,heframe⟩ :=
    AmbientHeader.execution n a haheader
      ((haframe 0 (by decide) (by decide)).trans (hlow 0 (by decide)))
      ((haframe 1 (by decide) (by decide)).trans (hlow 1 (by decide)))
      ((haframe 267 (by decide) (by decide)).trans hambient)
  refine ⟨_,e,?_,ha.eval.seq he.eval,?_,?_,?_,?_,?_,?_⟩
  · unfold preparationTime
    omega
  · exact (heframe 265 (by decide) (by decide) (by decide)).trans habody
  · exact (heframe 258 (by decide) (by decide) (by decide)).trans haheader
  · rw [hew]; exact hw
  · rw [hew]; exact hlen
  · intro i hi
    by_cases h0 : i = 0
    · subst i; exact he0
    by_cases h1 : i = 1
    · subst i; exact he1
    have h265 : i ≠ 265 := by intro h; subst i; omega
    have h258 : i ≠ 258 := by intro h; subst i; omega
    have h267 : i ≠ 267 := by intro h; subst i; omega
    exact (heframe i h0 h1 h267).trans ((haframe i h265 h258).trans (hlow i hi))
  · intro i hi h265 h258 h267
    have h0 : i ≠ 0 := by intro h; subst i; omega
    have h1 : i ≠ 1 := by intro h; subst i; omega
    exact (heframe i h0 h1 h267).trans (haframe i h265 h258)

def command (leaf : Code) : Code := .seq preparation (rawBodyCommand leaf)

/-- One trace from external raw input through normalization and the native
DFS export. Parameter words and the physical leaf are deliberately still
premises; the input loading and ambient conversion are now charged. -/
theorem execution {n : Nat} (F : RawCNF n)
    (threshold : List Bool) (leaf : Code) (d : Data)
    (leafTime parameterBound bound : Nat)
    (hwidth : ∀ C ∈ F, C.length ≤ 3)
    (hthreshold : BinaryArithmetic.toNat threshold = scheduleThreshold n)
    (hsource : d.stacks 256 = rawInputWord F)
    (hbody : d.stacks 265 = []) (hheader : d.stacks 258 = [])
    (hambient : d.stacks 267 = [])
    (hthresholdPort : d.stacks 259 = threshold)
    (hpending : d.stacks 257 = []) (htotal : d.stacks 260 = [])
    (hleft : d.stacks 261 = []) (hright : d.stacks 262 = [])
    (hleafEmpty : d.stacks 263 = [])
    (hlow : ∀ i, i.val < 256 → d.stacks i = [])
    (hdimension : BinaryArithmetic.toNat (d.stacks 264) =
      4 * BinaryArithmetic.toNat threshold ^ (3 - 1))
    (hparameterLength : (d.stacks 264).length ≤ parameterBound)
    (hsetup : stackBits d.stacks + preparationTime F +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound)
    (houter : outerSpace n F.length threshold.length ≤ bound)
    (hleaf : LeafContract (n := n) 3 threshold parameterBound leaf leafTime bound) :
    ∃ visits t e, t ≤ preparationTime F +
      (3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
        (8 * SparseCountProgram.formulaBound n 3 + 16 +
          (visits * (visitTime 3 n (SparseCountProgram.formulaBound n 3)
            threshold.length leafTime bound + 1) + 1) +
          (2 * bound + 7 * (n + 1) + 11))) ∧
      BoundedEval (command leaf) t d e (1224 * bound + 7 * n + 19) ∧
      e.stacks 256 = binaryNat (rawCount F) ∧
      Transitions 3 (scheduleThreshold n) visits
        ⟨[⟨ExecCNF.normalize OAI.Algorithms.SubexponentialSAT.SAT.Literal.negate F, 0⟩], 0⟩
        ⟨[], rawCount F⟩ ∧
      (visits : ℝ) ≤
        ((SparseCharging.depthConstant 3 (scheduleThreshold n) * n + 1 : Nat) : ℝ)^2 *
        (2 : ℝ)^((n : ℝ) / scheduleScale n) := by
  obtain ⟨tp,a,htp,hp,habody,haheader,haambient,halen,halow,hframe⟩ :=
    preparation_execution F d hsource hbody hheader hambient hlow
  have hbits := trace_dataBits (compiled preparation 256 256)
    (compiled_trace hp 256 256)
  change stackBits a.stacks ≤ stackBits d.stacks + tp at hbits
  have hstart : stackBits a.stacks +
      3300 * ((SparseCountProgram.encodeBody F).length + 1)^2 +
      8 * SparseCountProgram.formulaBound n 3 + 16 ≤ bound := by omega
  have hd := hframe 264 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨visits,t,e,ht,he,hout,htrace,hsharp⟩ :=
    rawBody_execution F threshold leaf a leafTime parameterBound bound hwidth hthreshold
      habody haheader
      ((hframe 259 (by decide) (by decide) (by decide) (by decide)).trans hthresholdPort)
      ((hframe 257 (by decide) (by decide) (by decide) (by decide)).trans hpending)
      ((hframe 260 (by decide) (by decide) (by decide) (by decide)).trans htotal)
      ((hframe 261 (by decide) (by decide) (by decide) (by decide)).trans hleft)
      ((hframe 262 (by decide) (by decide) (by decide) (by decide)).trans hright)
      ((hframe 263 (by decide) (by decide) (by decide) (by decide)).trans hleafEmpty)
      halow (by rw [hd]; exact hdimension) haambient
      (by rw [hd]; exact hparameterLength) (halen.trans (by omega))
      hstart houter hleaf
  have hpBound : BoundedEval preparation tp d a (1224 * bound + 7*n + 19) := by
    refine ⟨hp, ?_⟩
    intro p c hpt hc i
    have hg := trace_dataBits (compiled preparation 256 256) hc
    change stackBits c.stacks ≤ stackBits d.stacks + p at hg
    have hi : (c.stacks i).length ≤ stackBits c.stacks :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((c.stacks j).length))
        (Finset.mem_univ i)
    omega
  exact ⟨visits,tp+t,e,by omega,hpBound.seq he,hout,htrace,hsharp⟩

#print axioms preparation_execution
#print axioms execution
end GIR.Complexity.RawInputDFS

namespace GIR.Complexity.MeasuredMultiplicity
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.SAT.Occurrence

abbrev Data := StructuredProgram.State 4 3
abbrev Code := Cmd 4 3

private def cancelRegs : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
private def cancelPorts : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
private def shiftPorts : Fin 2 ↪ Fin 3 where
  toFun := ![0,2]
  inj' := by decide

def cancel : Code := .call (ProgramLinking.liftProgram UnusedHeaderMachine.program
  cancelRegs cancelPorts)

def shift : Code := .call (ProgramLinking.liftProgram MultiplicityMachine.program
  (Equiv.refl (Fin 4)).toEmbedding shiftPorts)

def command : Code := .seq cancel shift

/-- One actual linked program on three physical stacks. The marker suffix
is retained, the ambient header becomes its original suffix, and the
canonical count is restored. No free reset between the two programs. -/
theorem execution (n : Nat) (f : GIR.CNF.Formula) (c : Nat)
    (d : Data) (a b : List Bool)
    (hv : validInput n f = true)
    (ha : d.stacks 0 = List.replicate n true ++ false :: a)
    (hb : d.stacks 1 = UnusedHeaderBoundary.markers n f ++ false :: b)
    (hc : d.stacks 2 = binaryNat c) :
    ∃ t e, t ≤ 6*n+14 ∧ Eval command t d e ∧
      e.stacks 0 = a ∧ e.stacks 1 = b ∧
      e.stacks 2 = binaryNat (2^(reduce n f).unused*c) := by
  let p := projectState cancelRegs cancelPorts d
  obtain ⟨q, hq, hhalt, hheader, hmarkers, _⟩ :=
    UnusedHeaderBoundary.header_runs n f hv
      (p.withPC (some UnusedHeaderMachine.program.entry)) a b rfl ha hb
  let q' := StructuredProgram.State.ofCfg q
  have htrace : Trace UnusedHeaderMachine.program (6*(UnusedHeaderBoundary.markers n f).length+6)
      (p.withPC (some UnusedHeaderMachine.program.entry)) (q'.withPC none) := by
    have heq : q'.withPC none = q := by
      cases q
      simp_all [q', StructuredProgram.State.ofCfg, StructuredProgram.State.withPC]
    rw [heq]
    exact hq
  let m := embedState cancelRegs cancelPorts d q'
  have hec : Eval cancel (6*(UnusedHeaderBoundary.markers n f).length+6) d m :=
    eval_call_from_state UnusedHeaderMachine.program cancelRegs cancelPorts d
      cancelRegs.injective cancelPorts.injective htrace
  have hm0 : m.stacks 0 = List.replicate (reduce n f).unused true ++ false :: a :=
    (embedState_stack cancelRegs cancelPorts d q' cancelPorts.injective 0).trans hheader
  have hm1 : m.stacks 1 = b :=
    (embedState_stack cancelRegs cancelPorts d q' cancelPorts.injective 1).trans hmarkers
  have hm2 : m.stacks 2 = binaryNat c :=
    (embedState_stack_frame cancelRegs cancelPorts d q' 2 (by decide)).trans hc
  let regs := (Equiv.refl (Fin 4)).toEmbedding
  let s := projectState regs shiftPorts m
  have hn : binaryNat c ≠ [] := by
    by_cases hz : c = 0
    · simp [hz]
    · obtain ⟨xs,hxs⟩ := binaryNat_eq_append_true hz
      simp [hxs]
  obtain ⟨z,hz,hzhalt,hz0,hz2,_⟩ :=
    MultiplicityMachine.program_runs (reduce n f).unused
      (s.withPC (some MultiplicityMachine.program.entry)) (binaryNat c) a rfl hm0 hm2 hn
  let z' := StructuredProgram.State.ofCfg z
  have hzt : Trace MultiplicityMachine.program
      (8+(reduce n f).unused*(if binaryNat c == [false] then 4 else 6))
      (s.withPC (some MultiplicityMachine.program.entry)) (z'.withPC none) := by
    have heq : z'.withPC none = z := by
      cases z
      simp_all [z', StructuredProgram.State.ofCfg, StructuredProgram.State.withPC]
    rw [heq]
    exact hz
  let e := embedState regs shiftPorts m z'
  have hes : Eval shift (8+(reduce n f).unused*(if binaryNat c == [false] then 4 else 6)) m e :=
    eval_call_from_state MultiplicityMachine.program regs shiftPorts m
      regs.injective shiftPorts.injective hzt
  obtain ⟨receipt,hr,hword,_,_⟩ :=
    MultiplicityWord.restore_binaryNat (reduce n f).unused c a
  rw [Encoding.encodeNat] at hr
  have hr' := MultiplicityWord.restore_header (reduce n f).unused a (binaryNat c)
  have hreceipt : receipt.word =
      (if binaryNat c == [false] then binaryNat c
        else List.replicate (reduce n f).unused false ++ binaryNat c) := by
    rw [List.append_assoc] at hr
    rw [hr'] at hr
    exact congrArg MultiplicityWord.Receipt.word (Option.some.inj hr.symm)
  have hbudget := UnusedHeaderBoundary.two_stage_budget n f hv
  refine ⟨_,e,?_,hec.seq hes,?_,?_,?_⟩
  · cases binaryNat c == [false] <;> simp <;> omega
  · exact (embedState_stack regs shiftPorts m z' shiftPorts.injective 0).trans hz0
  · exact (embedState_stack_frame regs shiftPorts m z' 1 (by decide)).trans hm1
  · exact (embedState_stack regs shiftPorts m z' shiftPorts.injective 1).trans
      (hz2.trans (hreceipt.symm.trans hword))

#print axioms execution
end GIR.Complexity.MeasuredMultiplicity
