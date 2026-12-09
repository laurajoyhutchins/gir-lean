import GIR.Complexity.Machine.RetrievalMaskDistance
import GIR.Complexity.Machine.UnaryCancelTrace
import GIR.Complexity.Geography.CoefficientWork

/-! The cutoff test is an actual fixed machine call, not an admission
hypothesis. Cancel the distance from the cutoff. If cancellation fails,
the two unary operands are restored exactly and the nonzero arithmetic
branch is run. If it succeeds the initially empty magnitude is zero.
Equal mask widths remain the allocator's input contract. -/
namespace GIR.Complexity.RetrievalCutoff
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls BinaryArithmetic GIR.RobustRetrieval
open BinomialCountedLoop (Data Code)
open RetrievalMaskDistance (scanState)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

def regs : Fin 4 → Fin 8 := ![0,1,2,3]
def stacksPort : Fin 3 → Fin 16 := ![15,4,5]
theorem regs_injective : Function.Injective regs := by decide
theorem stacksPort_injective : Function.Injective stacksPort := by decide

def compareProgram := StructuredProgram.compiled UnaryCancelMachine.cancelCommand 0 0
def compare : Code := .call (ProgramLinking.liftProgram compareProgram regs stacksPort)

/-- Compare d against r, retaining r and retaining d on the failed
cancellation (nonzero coefficient) branch. The Boolean flag is exactly
d ≥ r. The cost depends on r, not on the possibly larger cutoff. -/
theorem compare_eval (rs : Fin 8 → Bool) (r d : Nat) :
    ∃ u rf, u ≤ 12*r+8 ∧
      Eval compare u (scanState rs [] [] r d)
        (scanState rf [] [] r (if d < r then d else d-r)) ∧
      rf 3 = decide (r ≤ d) := by
  let f := scanState rs [] [] r d
  let x := UnaryCancelMachine.data (rs ∘ regs) d r 0
  let y := UnaryCancelMachine.restoreReady (decide (d < r))
    (if d < r then d else d-r) r 0
  obtain ⟨u,hu,he⟩ := UnaryCancelMachine.cancelCommand_eval (rs ∘ regs) d r
  change StructuredProgram.Eval UnaryCancelMachine.cancelCommand u x y at he
  have ht : Trace compareProgram (u+1)
      (x.withPC (some compareProgram.entry)) (y.withPC none) :=
    StructuredProgram.compiled_halt_trace he 0 0
  have hc := eval_call_lifted compareProgram regs stacksPort f regs_injective
    stacksPort_injective (a := x) (b := y) ht
  have hx : embedState regs stacksPort f x = f := by
    apply embedState_eq_of_ports regs stacksPort f f x regs_injective stacksPort_injective
    · intro i; rfl
    · intro i hi; rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi; rfl
  let rf := (embedState regs stacksPort f y).regs
  have hy : embedState regs stacksPort f y =
      scanState rf [] [] r (if d < r then d else d-r) := by
    apply embedState_eq_of_ports regs stacksPort f _ y regs_injective stacksPort_injective
    · intro i; exact embedState_register regs stacksPort f y regs_injective i
    · intro i hi; exact embedState_register_frame regs stacksPort f y i hi
    · intro i; fin_cases i <;> rfl
    · intro i hi
      fin_cases i <;> first | rfl |
        exact (hi ⟨0,rfl⟩).elim | exact (hi ⟨1,rfl⟩).elim
  have hflag : rf 3 = decide (r ≤ d) := by
    have hh := embedState_register regs stacksPort f y regs_injective (3 : Fin 4)
    change rf 3 = !decide (d < r) at hh
    rw [hh]
    by_cases h : d < r
    · simp [h,show ¬ r ≤ d by omega]
    · simp [h,show r ≤ d by omega]
  rw [hx,hy] at hc
  exact ⟨u+1,rf,by omega,hc,hflag⟩

def nonzero : Code := .seq (.base RetrievalMaskDistance.dropOne)
  (.call BinomialInputPreparation.program)

def selectMagnitude : Code := .ite 3 (.base .skip) nonzero

def command : Code := .seq (.base RetrievalMaskDistance.scan)
  (.seq compare selectMagnitude)

def program := StructuredCalls.compiled command 5 0

def timeBound (W : Nat) : Nat := 2500*(W+2)^3

/-- All admitted equal-width masks are handled, including zero coefficients.
The cutoff comparison and all preparation are in the fixed instruction
table. The output is unsigned; sign emission is a separate obligation. -/
theorem magnitude_eval (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) :
    ∃ (u : Nat) (out : Data), u ≤ timeBound s.length ∧
      Trace program u ((scanState rs s t 0 d).withPC (some program.entry))
        (out.withPC none) ∧
      toNat (out.stacks 0) = (GIR.Linear.coefficient s t d).natAbs := by
  obtain ⟨u,ra,hu,hs⟩ := RetrievalMaskDistance.scan_eval rs s t d hl
  let r := miss s t
  obtain ⟨v,rb,hv,hc,hflag⟩ := compare_eval ra r d
  have hr : r ≤ s.length := GIR.Complexity.miss_le_width s t
  have habs := GIR.Linear.coefficient_abs s t d
  by_cases hd : d < r
  · have hc' : Eval compare v (scanState ra [] [] r d) (scanState rb [] [] r d) := by
      simpa only [hd,ite_true] using hc
    have hflag' : rb 3 = false := by rw [hflag]; simp [show ¬ r ≤ d by omega]
    have hpos : r = (r-1)+1 := by omega
    have hdrop := RetrievalMaskDistance.dropOne_eval rb (r-1) d
    rw [← hpos] at hdrop
    obtain ⟨w,out,hw,ha,hq,_,_⟩ :=
      BinomialInputPreparation.program_eval (readRegs rb 0 1 (some true)) (r-1) d (by omega)
    have hbranch : Eval selectMagnitude (1+w+1) (scanState rb [] [] r d) out :=
      .ite_false hflag' (.seq (.base hdrop) (.call _ ha))
    have he : Eval command (u+(v+(1+w+1))) (scanState rs s t 0 d) out :=
      .seq (.base hs) (.seq hc' hbranch)
    have hb := hw.trans (BinomialInputPreparation.totalBound_cubic (r-1) d (by omega))
    have hb' : w ≤ 2400*(s.length+2)^3 :=
      hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))
    have htrace := StructuredCalls.compiled_halt_trace he 5 0
    refine ⟨_,out,?_,htrace,?_⟩
    · unfold timeBound
      have hpow : s.length+2 ≤ (s.length+2)^3 := by
        simpa only [Nat.pow_one] using
          (Nat.pow_le_pow_right (show 0 < s.length+2 by omega) (show 1 ≤ 3 by decide))
      omega
    · rw [hq,habs]
      have hd' : d < miss s t := hd
      simp [hl,hd',statsRun_correct,r]
  · have hc' : Eval compare v (scanState ra [] [] r d) (scanState rb [] [] r (d-r)) := by
      simpa only [hd,ite_false] using hc
    have hflag' : rb 3 = true := by rw [hflag]; simp [show r ≤ d by omega]
    let out := scanState rb [] [] r (d-r)
    have hbranch : Eval selectMagnitude 1 out out := .ite_true hflag' (.base (.skip _))
    have he : Eval command (u+(v+1)) (scanState rs s t 0 d) out :=
      .seq (.base hs) (.seq hc' hbranch)
    have htrace := StructuredCalls.compiled_halt_trace he 5 0
    refine ⟨_,out,?_,htrace,?_⟩
    · unfold timeBound
      have hpow : s.length+2 ≤ (s.length+2)^3 := by
        simpa only [Nat.pow_one] using
          (Nat.pow_le_pow_right (show 0 < s.length+2 by omega) (show 1 ≤ 3 by decide))
      omega
    · rw [habs]
      have hd' : ¬ d < miss s t := hd
      simp [hl,hd',out,scanState]

#print axioms compare_eval
#print axioms magnitude_eval
end GIR.Complexity.RetrievalCutoff
