import OAI.Algorithms.SubexponentialSAT.BitProgram

/-! Fixed Boolean-stack program for the occurrence multiplicity boundary.
Stack 0 holds the unary header followed by any suffix; stack 1 holds the
canonical little-endian reduced count. Register 1 signals successful header
termination at halt. Register 2 stores the nonzero flag. No numeric registers.
The program accepts a nonempty count word; canonicality is proved separately.
-/
namespace GIR.Complexity.MultiplicityMachine
open OAI.Algorithms.SubexponentialSAT.BitProgram

abbrev Config := Cfg 4 2 11

def program : Program 4 2 11 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .pop 1 0 1 1
    | 1 => .peek 1 2 3 2
    | 2 => .push 1 0 3
    | 3 => .bor 2 0 3 4
    | 4 => .pop 0 0 1 5
    | 5 => .branch 1 6 10
    | 6 => .branch 0 7 10
    | 7 => .branch 2 8 4
    | 8 => .set 0 false 9
    | 9 => .push 1 0 4
    | _ => .halt

@[simp] private theorem code0 : program.code 0 = .pop 1 0 1 1 := rfl
@[simp] private theorem code1 : program.code 1 = .peek 1 2 3 2 := rfl
@[simp] private theorem code2 : program.code 2 = .push 1 0 3 := rfl
@[simp] private theorem code3 : program.code 3 = .bor 2 0 3 4 := rfl
@[simp] private theorem code4 : program.code 4 = .pop 0 0 1 5 := rfl
@[simp] private theorem code5 : program.code 5 = .branch 1 6 10 := rfl
@[simp] private theorem code6 : program.code 6 = .branch 0 7 10 := rfl
@[simp] private theorem code7 : program.code 7 = .branch 2 8 4 := rfl
@[simp] private theorem code8 : program.code 8 = .set 0 false 9 := rfl
@[simp] private theorem code9 : program.code 9 = .push 1 0 4 := rfl
@[simp] private theorem code10 : program.code 10 = .halt := rfl

/-- Bounded simulation is solely a proof convenience for short, fixed
instruction blocks. It invokes the actual finite-program step. -/
private def run : Nat → Config → Option Config
  | 0, c => some c
  | n+1, c => (step program c).bind (run n)

private theorem run_trace (n : Nat) (c d : Config) (h : run n c = some d) :
    Trace program n c d := by
  induction n generalizing c with
  | zero =>
    simp [run] at h
    subst d
    exact .refl _
  | succ n ih =>
    cases hs : step program c with
    | none => simp [run, hs] at h
    | some c' =>
      exact .cons hs (ih c' (by simpa [run, hs] using h))

private theorem trace_append {n m : Nat} {a b c : Config}
    (h : Trace program n a b) (g : Trace program m b c) :
    Trace program (m+n) a c := by
  induction h with
  | refl => exact g
  | cons hstep _ ih => exact .cons hstep (ih g)

private theorem setup (c : Config) (w header : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = header)
    (hw : c.stacks 1 = w) (hn : w ≠ []) :
    ∃ d : Config, Trace program 4 c d ∧ d.pc = some 4 ∧
      d.stacks 0 = header ∧ d.stacks 1 = w ∧ d.regs 2 = !(w == [false]) := by
  have h : ∃ d : Config, run 4 c = some d ∧ d.pc = some 4 ∧
      d.stacks 0 = header ∧ d.stacks 1 = w ∧ d.regs 2 = !(w == [false]) := by
    cases w with
    | nil => contradiction
    | cons b tail =>
      cases b <;> cases tail <;>
        simp (disch := decide) [run, step, hp, hh, hw, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace 4 c d hd, hrest⟩

private theorem consume_true (c : Config) (p : Bool) (w header : List Bool)
    (hp : c.pc = some 4) (hh : c.stacks 0 = true :: header)
    (hw : c.stacks 1 = w) (hpos : c.regs 2 = p) :
    ∃ d : Config, Trace program (if p then 6 else 4) c d ∧ d.pc = some 4 ∧
      d.stacks 0 = header ∧ d.stacks 1 = (if p then false :: w else w) ∧
      d.regs 2 = p := by
  have h : ∃ d : Config, run (if p then 6 else 4) c = some d ∧ d.pc = some 4 ∧
      d.stacks 0 = header ∧ d.stacks 1 = (if p then false :: w else w) ∧
      d.regs 2 = p := by
    cases p <;> simp (disch := decide) [run, step, hp, hh, hw, hpos, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace _ c d hd, hrest⟩

private theorem finish (c : Config) (w rest : List Bool)
    (hp : c.pc = some 4) (hh : c.stacks 0 = false :: rest)
    (hw : c.stacks 1 = w) :
    ∃ d : Config, Trace program 4 c d ∧ d.pc = none ∧
      d.stacks 0 = rest ∧ d.stacks 1 = w ∧ d.regs 1 = true := by
  have h : ∃ d : Config, run 4 c = some d ∧ d.pc = none ∧
      d.stacks 0 = rest ∧ d.stacks 1 = w ∧ d.regs 1 = true := by
    simp (disch := decide) [run, step, hp, hh, hw, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace _ c d hd, hrest⟩

private theorem loop (u : Nat) (p : Bool) (c : Config) (w rest : List Bool)
    (hp : c.pc = some 4) (hh : c.stacks 0 = List.replicate u true ++ false :: rest)
    (hw : c.stacks 1 = w) (hpos : c.regs 2 = p) :
    ∃ d : Config, Trace program (4 + u*(if p then 6 else 4)) c d ∧ d.pc = none ∧
      d.stacks 0 = rest ∧ d.stacks 1 = (if p then List.replicate u false ++ w else w) ∧
      d.regs 1 = true := by
  induction u generalizing c w with
  | zero => simpa using finish c w rest hp (by simpa using hh) hw
  | succ u ih =>
    obtain ⟨mid, ht, hp', hh', hw', hpos'⟩ :=
      consume_true c p w (List.replicate u true ++ false :: rest) hp (by simpa [List.replicate_succ] using hh) hw hpos
    obtain ⟨d, ht', hhalt, hs, hout, hsuccess⟩ := ih mid _ hp' hh' hw' hpos'
    refine ⟨d, ?_, hhalt, hs, ?_, hsuccess⟩
    · have h := trace_append ht ht'
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact h
    · cases p <;> simp [List.replicate_succ', List.append_assoc] at hout ⊢ <;> exact hout

/-- Exact trace count, including the setup and the terminal halt. The flag
is calculated from the actual input, not supplied as advice. -/
theorem program_runs (u : Nat) (c : Config) (w rest : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = List.replicate u true ++ false :: rest)
    (hw : c.stacks 1 = w) (hn : w ≠ []) :
    ∃ d : Config, Trace program (8 + u*(if w == [false] then 4 else 6)) c d ∧
      d.pc = none ∧ d.stacks 0 = rest ∧
      d.stacks 1 = (if w == [false] then w else List.replicate u false ++ w) ∧
      d.regs 1 = true := by
  obtain ⟨mid, ht, hp', hh', hw', hpos⟩ := setup c w _ hp hh hw hn
  obtain ⟨d, ht', hhalt, hs, hout, hsuccess⟩ := loop u _ mid w rest hp' hh' hw' hpos
  refine ⟨d, ?_, hhalt, hs, ?_, hsuccess⟩
  · have h := trace_append ht ht'
    cases he : w == [false] <;> simp [he] at h ⊢ <;>
      first
      | rw [show 8 + u*6 = (4 + u*6)+4 by omega]; exact h
      | rw [show 8 + u*4 = (4 + u*4)+4 by omega]; exact h
  · cases he : w == [false] <;> simpa [he] using hout

/-- The complete Boolean-stack trace uses at most six instructions per
unused variable, plus eight fixed setup/termination instructions. -/
theorem program_runs_linear (u : Nat) (c : Config) (w rest : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = List.replicate u true ++ false :: rest)
    (hw : c.stacks 1 = w) (hn : w ≠ []) :
    ∃ d : Config, RunsIn program (6*u+8) c d ∧ d.pc = none ∧
      d.stacks 0 = rest ∧ d.stacks 1 = (if w == [false] then w else List.replicate u false ++ w) ∧
      d.regs 1 = true := by
  obtain ⟨d, ht, hrest⟩ := program_runs u c w rest hp hh hw hn
  refine ⟨d, ⟨_, ?_, ht⟩, hrest⟩
  cases w == [false] <;> simp <;> omega

private theorem refuse_loop (u : Nat) (p : Bool) (c : Config) (w : List Bool)
    (hp : c.pc = some 4) (hh : c.stacks 0 = List.replicate u true)
    (hw : c.stacks 1 = w) (hpos : c.regs 2 = p) :
    ∃ d : Config, Trace program (3 + u*(if p then 6 else 4)) c d ∧
      d.pc = none ∧ d.regs 1 = false := by
  induction u generalizing c w with
  | zero =>
    have h : ∃ d : Config, run 3 c = some d ∧ d.pc = none ∧ d.regs 1 = false := by
      simp (disch := decide) [run, step, hp, hh, execInstr, readRegs]
    obtain ⟨d, hd, hrest⟩ := h
    exact ⟨d, by simpa using run_trace 3 c d hd, hrest⟩
  | succ u ih =>
    obtain ⟨mid, ht, hp', hh', hw', hpos'⟩ :=
      consume_true c p w (List.replicate u true) hp (by simpa [List.replicate_succ] using hh) hw hpos
    obtain ⟨d, ht', hhalt, hfailure⟩ := ih mid _ hp' hh' hw' hpos'
    refine ⟨d, ?_, hhalt, hfailure⟩
    have h := trace_append ht ht'
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact h

/-- No terminator is distinguishable from a successful zero count. Partial
output on refusal is deliberately not certified as a count. -/
theorem program_refuses (u : Nat) (c : Config) (w : List Bool)
    (hp : c.pc = some 0) (hh : c.stacks 0 = List.replicate u true)
    (hw : c.stacks 1 = w) (hn : w ≠ []) :
    ∃ d : Config, RunsIn program (6*u+7) c d ∧ d.pc = none ∧ d.regs 1 = false := by
  obtain ⟨mid, ht, hp', hh', hw', hpos⟩ := setup c w _ hp hh hw hn
  obtain ⟨d, ht', hhalt, hfailure⟩ := refuse_loop u _ mid w hp' hh' hw' hpos
  refine ⟨d, ⟨_, ?_, trace_append ht ht'⟩, hhalt, hfailure⟩
  cases w == [false] <;> simp <;> omega

#print axioms program_runs
#print axioms program_refuses
#print axioms program_runs_linear
end GIR.Complexity.MultiplicityMachine
