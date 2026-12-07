import OAI.Algorithms.SubexponentialSAT.BitProgram

/-! A fixed Boolean-stack program for exact word equality, including
length mismatch and early exit. Inputs are consumed; the result is pushed
on a separate output stack. No unbounded instruction or cost oracle. -/
namespace GIR.Complexity
open OAI.Algorithms.SubexponentialSAT
open BitProgram

/-- Four bit registers (two values, two presence flags), three stacks,
and eleven fixed control labels, independent of the operand lengths. -/
def wordEqProgram : Program 4 3 11 where
  inputStack := 0
  outputStack := 2
  entry := 0
  code := fun i =>
    match i.val with
    | 0 => .pop 0 0 1 1
    | 1 => .pop 1 2 3 2
    | 2 => .branch 1 3 6
    | 3 => .branch 3 4 8
    | 4 => .bxor 0 0 2 5
    | 5 => .branch 0 8 0
    | 6 => .branch 3 8 7
    | 7 => .set 0 true 9
    | 8 => .set 0 false 9
    | 9 => .push 2 0 10
    | _ => .halt

@[simp] theorem wordEqCode0 : wordEqProgram.code 0 = .pop 0 0 1 1 := rfl
@[simp] theorem wordEqCode1 : wordEqProgram.code 1 = .pop 1 2 3 2 := rfl
@[simp] theorem wordEqCode2 : wordEqProgram.code 2 = .branch 1 3 6 := rfl
@[simp] theorem wordEqCode3 : wordEqProgram.code 3 = .branch 3 4 8 := rfl
@[simp] theorem wordEqCode4 : wordEqProgram.code 4 = .bxor 0 0 2 5 := rfl
@[simp] theorem wordEqCode5 : wordEqProgram.code 5 = .branch 0 8 0 := rfl
@[simp] theorem wordEqCode6 : wordEqProgram.code 6 = .branch 3 8 7 := rfl
@[simp] theorem wordEqCode7 : wordEqProgram.code 7 = .set 0 true 9 := rfl
@[simp] theorem wordEqCode8 : wordEqProgram.code 8 = .set 0 false 9 := rfl
@[simp] theorem wordEqCode9 : wordEqProgram.code 9 = .push 2 0 10 := rfl
@[simp] theorem wordEqCode10 : wordEqProgram.code 10 = .halt := rfl

def wordEqStart (regs : Fin 4 → Bool) (xs ys out : List Bool) : Cfg 4 3 11 :=
  ⟨some 0, regs, fun k => if k = 0 then xs else if k = 1 then ys else out⟩

def wordEqSteps : Nat → Cfg 4 3 11 → Option (Cfg 4 3 11)
  | 0, c => some c
  | n+1, c => (step wordEqProgram c).bind (wordEqSteps n)

theorem wordEqSteps_trace (n : Nat) (a b : Cfg 4 3 11)
    (h : wordEqSteps n a = some b) : Trace wordEqProgram n a b := by
  induction n generalizing a with
  | zero => simp [wordEqSteps] at h; subst b; exact .refl _
  | succ n ih =>
    cases hs : step wordEqProgram a with
    | none => simp [wordEqSteps,hs] at h
    | some c =>
      apply Computation.Trace.cons hs
      apply ih
      simpa [wordEqSteps,hs] using h

theorem wordEqSteps_append (n m : Nat) (a b c : Cfg 4 3 11)
    (h₁ : wordEqSteps n a = some b) (h₂ : wordEqSteps m b = some c) :
    wordEqSteps (n+m) a = some c := by
  induction n generalizing a with
  | zero => simp [wordEqSteps] at h₁; subst b; simpa using h₂
  | succ n ih =>
    cases hs : step wordEqProgram a with
    | none => simp [wordEqSteps,hs] at h₁
    | some d =>
      have h : wordEqSteps n d = some b := by simpa [wordEqSteps,hs] using h₁
      rw [show n+1+m = n+m+1 by omega]
      simpa [wordEqSteps,hs] using ih d h

/-- The matching-bit path returns to the entry point in exactly six
instructions. Its register values are irrelevant at the next entry. -/
theorem wordEq_match (r : Fin 4 → Bool) (a : Bool) (xs ys out : List Bool) :
    ∃ r', wordEqSteps 6 (wordEqStart r (a::xs) (a::ys) out) =
      some (wordEqStart r' xs ys out) := by
  cases a <;>
    simp [wordEqSteps,step,wordEqStart,execInstr,readRegs,Function.update] <;>
    funext k <;> by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;>
    simp_all [Function.update]

/-- Exact halt result from the first mismatch or simultaneous end. -/
theorem wordEq_finish (r : Fin 4 → Bool) (xs ys out : List Bool)
    (h : xs.head? ≠ ys.head? ∨ xs = [] ∧ ys = []) :
    ∃ t c, t ≤ 9 ∧ wordEqSteps t (wordEqStart r xs ys out) = some c ∧
      c.pc = none ∧ c.stacks 2 = (xs == ys)::out := by
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨7, _, by decide, rfl, rfl, ?_⟩
      rfl
    | cons b bs =>
      cases b <;> refine ⟨7, _, by decide, rfl, rfl, ?_⟩ <;> rfl
  | cons a as =>
    cases ys with
    | nil => cases a <;> refine ⟨7, _, by decide, rfl, rfl, ?_⟩ <;> rfl
    | cons b bs =>
      cases a <;> cases b <;> simp at h
      all_goals refine ⟨9, _, by decide, rfl, rfl, ?_⟩ <;> rfl

/-- Every input pair reaches a halted configuration with the correct
Boolean equality result. The bound counts actual BitProgram instructions. -/
theorem wordEq_execution (r : Fin 4 → Bool) (xs ys out : List Bool) :
    ∃ t c, t ≤ 6*xs.length+9 ∧ wordEqSteps t (wordEqStart r xs ys out) = some c ∧
      c.pc = none ∧ c.stacks 2 = (xs == ys)::out := by
  induction xs generalizing ys r with
  | nil =>
    have h : ([] : List Bool).head? ≠ ys.head? ∨ ([] : List Bool) = [] ∧ ys = [] := by
      cases ys <;> simp
    simpa using wordEq_finish r [] ys out h
  | cons a xs ih =>
    cases ys with
    | nil =>
      obtain ⟨t,c,ht,he,hpc,ho⟩ := wordEq_finish r (a::xs) [] out (by simp)
      exact ⟨t,c,by omega,he,hpc,ho⟩
    | cons b ys =>
      by_cases hab : a = b
      · subst b
        obtain ⟨r',hr⟩ := wordEq_match r a xs ys out
        obtain ⟨t,c,ht,he,hpc,ho⟩ := ih r' ys
        refine ⟨6+t,c,by simp only [List.length_cons]; omega,
          wordEqSteps_append 6 t _ _ _ hr he,hpc,?_⟩
        simpa using ho
      · obtain ⟨t,c,ht,he,hpc,ho⟩ := wordEq_finish r (a::xs) (b::ys) out (by simp [hab])
        exact ⟨t,c,by omega,he,hpc,ho⟩

theorem wordEq_runsIn (r : Fin 4 → Bool) (xs ys out : List Bool) :
    ∃ c, RunsIn wordEqProgram (6*xs.length+9) (wordEqStart r xs ys out) c ∧
      c.pc = none ∧ c.stacks 2 = (xs == ys)::out := by
  obtain ⟨t,c,ht,he,hpc,ho⟩ := wordEq_execution r xs ys out
  exact ⟨c,⟨t,ht,wordEqSteps_trace t _ _ he⟩,hpc,ho⟩

example : (wordEqSteps 7 (wordEqStart (fun _ => false) [] [] [])).map (fun c => c.stacks 2) = some [true] := by decide
example : (wordEqSteps 13 (wordEqStart (fun _ => true) [true] [true] [false])).map (fun c => c.stacks 2) = some [true,false] := by decide
example : (wordEqSteps 9 (wordEqStart (fun _ => false) [true,false] [false,true] [])).map (fun c => c.stacks 2) = some [false] := by decide
example : (wordEqSteps 7 (wordEqStart (fun _ => true) [] [false] [])).map (fun c => c.stacks 2) = some [false] := by decide

#print axioms wordEqSteps_trace
#print axioms wordEqSteps_append
#print axioms wordEq_match
#print axioms wordEq_finish
#print axioms wordEq_execution
#print axioms wordEq_runsIn
end GIR.Complexity
