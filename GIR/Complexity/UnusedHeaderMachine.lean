import OAI.Algorithms.SubexponentialSAT.BitProgram

/-! Cancel a unary distinct-used-variable header against a copy of the
ambient-variable header. Neither header is assumed to be produced for free.
The ambient input is certified; the used header is consumed up to its first
false terminator. Register 2 signals success. Stack 0 returns the unused
header, including its original suffix; stack 1 returns the used suffix.
-/
namespace GIR.Complexity.UnusedHeaderMachine
open OAI.Algorithms.SubexponentialSAT.BitProgram

abbrev Config := Cfg 3 2 9

def program : Program 3 2 9 where
  inputStack := 0
  outputStack := 0
  entry := 0
  code q := match q.val with
    | 0 => .set 2 false 1
    | 1 => .pop 1 0 1 2
    | 2 => .branch 1 3 8
    | 3 => .branch 0 4 7
    | 4 => .pop 0 0 1 5
    | 5 => .branch 1 6 8
    | 6 => .branch 0 1 8
    | 7 => .set 2 true 8
    | _ => .halt

@[simp] private theorem code0 : program.code 0 = .set 2 false 1 := rfl
@[simp] private theorem code1 : program.code 1 = .pop 1 0 1 2 := rfl
@[simp] private theorem code2 : program.code 2 = .branch 1 3 8 := rfl
@[simp] private theorem code3 : program.code 3 = .branch 0 4 7 := rfl
@[simp] private theorem code4 : program.code 4 = .pop 0 0 1 5 := rfl
@[simp] private theorem code5 : program.code 5 = .branch 1 6 8 := rfl
@[simp] private theorem code6 : program.code 6 = .branch 0 1 8 := rfl
@[simp] private theorem code7 : program.code 7 = .set 2 true 8 := rfl
@[simp] private theorem code8 : program.code 8 = .halt := rfl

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
    | some c' => exact .cons hs (ih c' (by simpa [run, hs] using h))

private theorem trace_append {n m : Nat} {a b c : Config}
    (h : Trace program n a b) (g : Trace program m b c) :
    Trace program (m+n) a c := by
  induction h with
  | refl => exact g
  | cons hstep _ ih => exact .cons hstep (ih g)

private theorem setup (c : Config) (hp : c.pc = some 0) :
    ∃ d : Config, Trace program 1 c d ∧ d.pc = some 1 ∧
      d.stacks = c.stacks ∧ d.regs 2 = false := by
  have h : ∃ d : Config, run 1 c = some d ∧ d.pc = some 1 ∧
      d.stacks = c.stacks ∧ d.regs 2 = false := by
    simp [run, step, hp, execInstr]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace 1 c d hd, hrest⟩

private theorem consume (c : Config) (ambient used : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = true :: ambient)
    (hu : c.stacks 1 = true :: used) (hf : c.regs 2 = false) :
    ∃ d : Config, Trace program 6 c d ∧ d.pc = some 1 ∧
      d.stacks 0 = ambient ∧ d.stacks 1 = used ∧ d.regs 2 = false := by
  have h : ∃ d : Config, run 6 c = some d ∧ d.pc = some 1 ∧
      d.stacks 0 = ambient ∧ d.stacks 1 = used ∧ d.regs 2 = false := by
    simp (disch := decide) [run, step, hp, ha, hu, hf, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace 6 c d hd, hrest⟩

private theorem finish (c : Config) (ambient used : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = ambient)
    (hu : c.stacks 1 = false :: used) :
    ∃ d : Config, Trace program 5 c d ∧ d.pc = none ∧
      d.stacks 0 = ambient ∧ d.stacks 1 = used ∧ d.regs 2 = true := by
  have h : ∃ d : Config, run 5 c = some d ∧ d.pc = none ∧
      d.stacks 0 = ambient ∧ d.stacks 1 = used ∧ d.regs 2 = true := by
    simp (disch := decide) [run, step, hp, ha, hu, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace 5 c d hd, hrest⟩

private theorem loop (m u : Nat) (c : Config) (a b : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = List.replicate (m+u) true ++ false :: a)
    (hu : c.stacks 1 = List.replicate m true ++ false :: b) (hf : c.regs 2 = false) :
    ∃ d : Config, Trace program (5+6*m) c d ∧ d.pc = none ∧
      d.stacks 0 = List.replicate u true ++ false :: a ∧
      d.stacks 1 = b ∧ d.regs 2 = true := by
  induction m generalizing c with
  | zero => simpa using finish c _ b hp (by simpa using ha) (by simpa using hu)
  | succ m ih =>
    have ha' : c.stacks 0 = true :: (List.replicate (m+u) true ++ false :: a) := by
      simpa [Nat.succ_add, List.replicate_succ] using ha
    obtain ⟨mid, ht, hp', hma, hmu, hmf⟩ := consume c _ _ hp ha'
      (by simpa [List.replicate_succ] using hu) hf
    obtain ⟨d, ht', hrest⟩ := ih mid hp' hma hmu hmf
    refine ⟨d, ?_, hrest⟩
    have h := trace_append ht ht'
    rw [show 5+6*(m+1) = (5+6*m)+6 by omega]
    exact h

/-- A certified ambient header and distinct-used header produce exactly the
unused header. Both trailing suffixes are preserved. -/
theorem program_runs (n m : Nat) (c : Config) (a b : List Bool) (hm : m ≤ n)
    (hp : c.pc = some 0) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = List.replicate m true ++ false :: b) :
    ∃ d : Config, Trace program (6*m+6) c d ∧ d.pc = none ∧
      d.stacks 0 = List.replicate (n-m) true ++ false :: a ∧
      d.stacks 1 = b ∧ d.regs 2 = true := by
  obtain ⟨mid, ht, hp', hs, hf⟩ := setup c hp
  have ha' : mid.stacks 0 = List.replicate (m+(n-m)) true ++ false :: a := by
    rw [hs, ha, show m+(n-m)=n by omega]
  obtain ⟨d, ht', hrest⟩ := loop m (n-m) mid a b hp' ha' (by rw [hs,hu]) hf
  refine ⟨d, ?_, hrest⟩
  rw [show 6*m+6 = (5+6*m)+1 by omega]
  exact trace_append ht ht'

private theorem overflow (c : Config) (a b : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = false :: a)
    (hu : c.stacks 1 = true :: b) (hf : c.regs 2 = false) :
    ∃ d : Config, Trace program 7 c d ∧ d.pc = none ∧ d.regs 2 = false := by
  have h : ∃ d : Config, run 7 c = some d ∧ d.pc = none ∧ d.regs 2 = false := by
    simp (config := { maxSteps := 1000000 }) (disch := decide) [run, step, hp, ha, hu, hf, execInstr, readRegs]
  obtain ⟨d, hd, hrest⟩ := h
  exact ⟨d, run_trace 7 c d hd, hrest⟩

private theorem overflow_loop (n extra : Nat) (c : Config) (a b : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = List.replicate (n+extra+1) true ++ false :: b)
    (hf : c.regs 2 = false) :
    ∃ d : Config, Trace program (6*n+7) c d ∧ d.pc = none ∧ d.regs 2 = false := by
  induction n generalizing c with
  | zero =>
    apply overflow c a (List.replicate extra true ++ false :: b) hp (by simpa using ha) _ hf
    simpa [List.replicate_succ] using hu
  | succ n ih =>
    have hu' : c.stacks 1 = true :: (List.replicate (n+extra+1) true ++ false :: b) := by
      rw [show n+1+extra+1 = (n+extra+1)+1 by omega] at hu
      simpa [List.replicate_succ] using hu
    obtain ⟨mid, ht, hp', hma, hmu, hmf⟩ := consume c _ _ hp
      (by simpa [List.replicate_succ] using ha) hu' hf
    obtain ⟨d, ht', hrest⟩ := ih mid hp' hma hmu hmf
    refine ⟨d, ?_, hrest⟩
    rw [show 6*(n+1)+7 = (6*n+7)+6 by omega]
    exact trace_append ht ht'

/-- Overcounted distinct variables refuse without producing a certified
unused header. The initial success flag is reset regardless of input. -/
theorem program_overflow (n m : Nat) (c : Config) (a b : List Bool) (hm : n < m)
    (hp : c.pc = some 0) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = List.replicate m true ++ false :: b) :
    ∃ d : Config, Trace program (6*n+8) c d ∧ d.pc = none ∧ d.regs 2 = false := by
  obtain ⟨mid, ht, hp', hs, hf⟩ := setup c hp
  have hu' : mid.stacks 1 = List.replicate (n+(m-n-1)+1) true ++ false :: b := by
    rw [hs, hu, show n+(m-n-1)+1=m by omega]
  obtain ⟨d, ht', hrest⟩ := overflow_loop n (m-n-1) mid a b hp' (by rw [hs,ha]) hu' hf
  refine ⟨d, ?_, hrest⟩
  rw [show 6*n+8 = (6*n+7)+1 by omega]
  exact trace_append ht ht'

private theorem missing_loop (m u : Nat) (c : Config) (a : List Bool)
    (hp : c.pc = some 1) (ha : c.stacks 0 = List.replicate (m+u) true ++ false :: a)
    (hu : c.stacks 1 = List.replicate m true) (hf : c.regs 2 = false) :
    ∃ d : Config, Trace program (6*m+3) c d ∧ d.pc = none ∧ d.regs 2 = false := by
  induction m generalizing c with
  | zero =>
    have h : ∃ d : Config, run 3 c = some d ∧ d.pc = none ∧ d.regs 2 = false := by
      simp (disch := decide) [run, step, hp, hu, hf, execInstr, readRegs]
    obtain ⟨d, hd, hrest⟩ := h
    exact ⟨d, by simpa using run_trace 3 c d hd, hrest⟩
  | succ m ih =>
    obtain ⟨mid, ht, hp', hma, hmu, hmf⟩ := consume c _ _ hp
      (by simpa [Nat.succ_add, List.replicate_succ] using ha)
      (by simpa [List.replicate_succ] using hu) hf
    obtain ⟨d, ht', hrest⟩ := ih mid hp' hma hmu hmf
    refine ⟨d, ?_, hrest⟩
    rw [show 6*(m+1)+3 = (6*m+3)+6 by omega]
    exact trace_append ht ht'

/-- A missing used-header terminator is distinguished from a successful
zero-unused result, when the used markers do not exceed ambient capacity. -/
theorem program_missing (n m : Nat) (c : Config) (a : List Bool) (hm : m ≤ n)
    (hp : c.pc = some 0) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = List.replicate m true) :
    ∃ d : Config, Trace program (6*m+4) c d ∧ d.pc = none ∧ d.regs 2 = false := by
  obtain ⟨mid, ht, hp', hs, hf⟩ := setup c hp
  have ha' : mid.stacks 0 = List.replicate (m+(n-m)) true ++ false :: a := by
    rw [hs, ha, show m+(n-m)=n by omega]
  obtain ⟨d, ht', hrest⟩ := missing_loop m (n-m) mid a hp' ha' (by rw [hs,hu]) hf
  refine ⟨d, ?_, hrest⟩
  rw [show 6*m+4 = (6*m+3)+1 by omega]
  exact trace_append ht ht'

/-- Every primitive source step only preserves or shrinks either stack. -/
theorem step_stack_le (c d : Config) (h : step program c = some d) (i : Fin 2) :
    (d.stacks i).length ≤ (c.stacks i).length := by
  cases hp : c.pc with
  | none => simp [step, hp] at h
  | some q =>
    have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by
      omega
    simp only [step, hp, Option.map_some, Option.some.injEq] at h
    subst d
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [execInstr] <;>
      have hi : i = 0 ∨ i = 1 := by omega
    all_goals rcases hi with rfl | rfl <;> simp <;> omega

/-- All-prefix space is bounded by the original two input stack lengths,
not by elapsed time. -/
theorem trace_stack_le (t : Nat) (c d : Config) (h : Trace program t c d) (i : Fin 2) :
    (d.stacks i).length ≤ (c.stacks i).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | cons hs _ ih => exact Nat.le_trans ih (step_stack_le _ _ hs i)

#print axioms program_runs
#print axioms program_overflow
#print axioms program_missing
#print axioms trace_stack_le
end GIR.Complexity.UnusedHeaderMachine
