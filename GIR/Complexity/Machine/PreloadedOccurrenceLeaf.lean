import GIR.Complexity.Machine.ScheduledCountOutput
import GIR.Complexity.Composition.UnusedHeaderBoundary
import GIR.Complexity.Machine.MultiplicityCompiled
import GIR.Complexity.Composition.MultiplicityBoundary
import GIR.Results.ExactLeaf
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Compose the actual canonical scheduled consumer, distinct-used header
cancellation and multiplicity shift on fixed disjoint ports. This closes
the downstream occurrence leaf on preloaded reduced-stream and marker
inputs. It is deliberately not a raw-input preparation theorem. -/
namespace GIR.Complexity.PreloadedOccurrenceLeaf
open GIR.Counting GIR.Algebra GIR.Scheme GIR.SAT.Occurrence GIR.Geography
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 23 16
abbrev Code := Cmd 23 16

def countRegs : Fin 19 → Fin 23 := Fin.castAdd 4
def countStacks : Fin 14 → Fin 16 := Fin.castAdd 2
def cancelRegs : Fin 3 → Fin 23 := ![19,20,21]
def cancelStacks : Fin 2 → Fin 16 := ![14,15]
def shiftRegs : Fin 4 → Fin 23 := ![19,20,21,22]
def shiftStacks : Fin 2 → Fin 16 := ![14,4]

theorem countRegs_inj : Function.Injective countRegs := Fin.castAdd_injective 19 4
theorem countStacks_inj : Function.Injective countStacks := Fin.castAdd_injective 14 2
theorem cancelRegs_inj : Function.Injective cancelRegs := by decide
theorem cancelStacks_inj : Function.Injective cancelStacks := by decide
theorem shiftRegs_inj : Function.Injective shiftRegs := by decide
theorem shiftStacks_inj : Function.Injective shiftStacks := by decide

def frame (n : Nat) (f : GIR.CNF.Formula) : Data :=
  ⟨fun _ => false,fun i => if i = 14 then List.replicate n true ++ [false]
    else if i = 15 then UnusedHeaderBoundary.markers n f ++ [false] else []⟩

def initial (a b g n : Nat) (f : GIR.CNF.Formula) : Data :=
  let r := reduce n f
  let d := ScheduledStreamInput.initial a b g r.n r.formula
  ⟨fun i => if h : i.val < 19 then d.regs ⟨i.val,h⟩ else (frame n f).regs i,
    fun i => if h : i.val < 14 then d.stacks ⟨i.val,h⟩ else (frame n f).stacks i⟩

theorem initial_eq (a b g n : Nat) (f : GIR.CNF.Formula) :
    initial a b g n f = embedState countRegs countStacks (frame n f)
      (ScheduledStreamInput.initial a b g (reduce n f).n (reduce n f).formula) := by
  symm
  apply embedState_eq_of_ports countRegs countStacks (frame n f) _ _ countRegs_inj countStacks_inj
  · intro i
    have h : (countRegs i).val < 19 := i.isLt
    simp only [initial, dif_pos h]
    congr 1
  · intro i hi
    have h : ¬ i.val < 19 := by
      intro h
      apply hi
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    simp only [initial,dif_neg h]
  · intro i
    have h : (countStacks i).val < 14 := i.isLt
    simp only [initial,dif_pos h]
    congr 1
  · intro i hi
    have h : ¬ i.val < 14 := by
      intro h
      apply hi
      exact ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    simp only [initial,dif_neg h]

def consume : Code := .call
  (ProgramLinking.liftProgram ScheduledCountOutput.program countRegs countStacks)

def cancel : Code := .call
  (ProgramLinking.liftProgram UnusedHeaderMachine.program cancelRegs cancelStacks)

def shift : Code := .call
  (ProgramLinking.liftProgram MultiplicityMachine.program shiftRegs shiftStacks)

def command : Code := .seq consume (.seq cancel shift)
def program := compiled command 12 4

theorem consume_eval (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) (hv : validInput n f = true) :
    let r := reduce n f
    ∃ (t : Nat) (e : Data), Eval consume t (initial a b g n f) e ∧
      t ≤ ScheduledStreamInput.timeBound a b g r.n r.formula+
        234*scheduledBucketExponent a b g r.n r.formula+365 ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount r.n r.formula) ∧
      e.stacks 14 = List.replicate n true ++ [false] ∧
      e.stacks 15 = UnusedHeaderBoundary.markers n f ++ [false] := by
  dsimp only
  let r := reduce n f
  obtain ⟨t,e,he,ht,hout,_⟩ := ScheduledCountOutput.execution a b g r.n r.formula
    ha hab hg (reduce_validGraph n f hv)
  let d := embedState countRegs countStacks (frame n f) e
  have hd : Eval consume t (initial a b g n f) d :=
    by
      rw [initial_eq]
      exact eval_call_lifted ScheduledCountOutput.program countRegs countStacks (frame n f)
        countRegs_inj countStacks_inj he
  refine ⟨t,d,hd,ht,?_,?_,?_⟩
  · exact (embedState_stack countRegs countStacks (frame n f) e countStacks_inj 4).trans hout
  · rw [embedState_stack_frame countRegs countStacks (frame n f) e 14 (by decide)]
    simp [frame]
  · rw [embedState_stack_frame countRegs countStacks (frame n f) e 15 (by decide)]
    simp [frame]

theorem cancel_eval (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) (d : Data)
    (h14 : d.stacks 14 = List.replicate n true ++ [false])
    (h15 : d.stacks 15 = UnusedHeaderBoundary.markers n f ++ [false]) :
    ∃ (t : Nat) (e : Data), Eval cancel t d e ∧ t = 6*(UnusedHeaderBoundary.markers n f).length+6 ∧
      e.stacks 14 = List.replicate (reduce n f).unused true ++ [false] ∧
      e.stacks 4 = d.stacks 4 := by
  let c := (projectState cancelRegs cancelStacks d).withPC (some UnusedHeaderMachine.program.entry)
  obtain ⟨v,ht,hhalt,hout,_,_⟩ := UnusedHeaderBoundary.header_runs n f hv c [] []
    (by rfl) h14 h15
  let b := StructuredProgram.State.ofCfg v
  let e := embedState cancelRegs cancelStacks d b
  have ht' : Trace UnusedHeaderMachine.program (6*(UnusedHeaderBoundary.markers n f).length+6)
      c (b.withPC none) := by
    have he : b.withPC none = v := by cases v; simp_all [b,StructuredProgram.State.ofCfg]
    rwa [he]
  have he : Eval cancel _ d e :=
    eval_call_from_state UnusedHeaderMachine.program cancelRegs cancelStacks d
      cancelRegs_inj cancelStacks_inj ht'
  exact ⟨_,e,he,rfl,(embedState_stack cancelRegs cancelStacks d b cancelStacks_inj 0).trans hout,
    embedState_stack_frame cancelRegs cancelStacks d b 4 (by decide)⟩

private theorem shifted_word (u c : Nat) :
    (if binaryNat c == [false] then binaryNat c else List.replicate u false ++ binaryNat c) =
      binaryNat (2^u*c) := by
  obtain ⟨r,hr,hw,_,_⟩ := MultiplicityWord.restore_binaryNat u c []
  have hh := MultiplicityWord.restore_header u [] (binaryNat c)
  rw [show Encoding.encodeNat u ++ [] = List.replicate u true ++ false :: [] by
    simp [Encoding.encodeNat]] at hr
  rw [hh] at hr
  exact (congrArg MultiplicityWord.Receipt.word (Option.some.inj hr)).trans hw

theorem shift_eval (u c : Nat) (d : Data)
    (h14 : d.stacks 14 = List.replicate u true ++ [false])
    (h4 : d.stacks 4 = binaryNat c) :
    ∃ (t : Nat) (e : Data), Eval shift t d e ∧ t ≤ 6*u+8 ∧
      e.stacks 4 = binaryNat (2^u*c) ∧ e.stacks 14 = [] := by
  let a := (projectState shiftRegs shiftStacks d).withPC (some MultiplicityMachine.program.entry)
  obtain ⟨v,⟨t,ht,htrace⟩,hhalt,hhead,hout,_⟩ :=
    MultiplicityMachine.program_runs_linear u a (binaryNat c) [] (by rfl) h14 h4 (binaryNat_ne_nil c)
  let b := StructuredProgram.State.ofCfg v
  let e := embedState shiftRegs shiftStacks d b
  have ht' : Trace MultiplicityMachine.program t a (b.withPC none) := by
    have he : b.withPC none = v := by cases v; simp_all [b,StructuredProgram.State.ofCfg]
    rwa [he]
  have he : Eval shift t d e :=
    eval_call_from_state MultiplicityMachine.program shiftRegs shiftStacks d shiftRegs_inj shiftStacks_inj ht'
  exact ⟨t,e,he,ht,(embedState_stack shiftRegs shiftStacks d b shiftStacks_inj 1).trans
    (hout.trans (shifted_word u c)),embedState_stack shiftRegs shiftStacks d b shiftStacks_inj 0 |>.trans hhead⟩

/-- The entire downstream leaf uses one fixed finite command. The
multiplicity budget includes both actual calls, with shared header and
count ports, and is independent of the number of reduced variables. -/
theorem command_eval (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) (hv : validInput n f = true) :
    let r := reduce n f
    ∃ (t : Nat) (e : Data), Eval command t (initial a b g n f) e ∧
      t ≤ ScheduledStreamInput.timeBound a b g r.n r.formula+
        234*scheduledBucketExponent a b g r.n r.formula+6*n+379 ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount n f) := by
  dsimp only
  let r := reduce n f
  obtain ⟨t,d,hd,ht,h4,h14,h15⟩ := consume_eval a b g n f ha hab hg hv
  obtain ⟨v,x,hx,hv',hx14,hx4⟩ := cancel_eval n f hv d h14 h15
  obtain ⟨u,e,he,hu,hout,_⟩ := shift_eval r.unused (GIR.CNF.modelCount r.n r.formula) x hx14 (hx4.trans h4)
  have hbudget := UnusedHeaderBoundary.two_stage_budget n f hv
  change u ≤ 6*(reduce n f).unused+8 at hu
  have hcount : GIR.CNF.modelCount n f = 2^r.unused*GIR.CNF.modelCount r.n r.formula := by
    simpa only [modelCount_eq_oracle] using oracle_eq_unusedFactor_mul_reducedOracle n f hv
  refine ⟨t+(v+u),e,hd.seq (hx.seq he),?_,?_⟩
  · omega
  · rwa [hcount]

theorem execution (a b g n : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g) (hv : validInput n f = true) :
    let r := reduce n f
    ∃ (t : Nat) (e : Data), Trace program t
        ((initial a b g n f).withPC (some program.entry)) (e.withPC none) ∧
      t ≤ ScheduledStreamInput.timeBound a b g r.n r.formula+
        234*scheduledBucketExponent a b g r.n r.formula+6*n+380 ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount n f) ∧
      ∀ j c, j ≤ t → Trace program j ((initial a b g n f).withPC (some program.entry)) c →
        dataBits c ≤ dataBits ((initial a b g n f).withPC (some program.entry))+t := by
  dsimp only
  obtain ⟨t,e,he,ht,hout⟩ := command_eval a b g n f ha hab hg hv
  refine ⟨t+1,e,compiled_halt_trace he 12 4,by omega,hout,?_⟩
  intro j c hj htrace
  exact (trace_dataBits program htrace).trans (Nat.add_le_add_left hj _)

#print axioms consume_eval
#print axioms cancel_eval
#print axioms shift_eval
#print axioms command_eval
#print axioms execution
end GIR.Complexity.PreloadedOccurrenceLeaf
