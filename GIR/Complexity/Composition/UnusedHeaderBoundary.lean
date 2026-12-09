import GIR.SAT.OccurrenceMultiplicity
import GIR.Complexity.Machine.UnusedHeaderMachine
import GIR.Complexity.Machine.MultiplicityMachine

/-! Bind unary cancellation to the same copy groups used by occurrence
reduction. This is a source-to-preloaded-machine boundary; production of the
copy groups and markers and relocation of the two programs remain separate.
-/
namespace GIR.Complexity.UnusedHeaderBoundary
open GIR.SAT.Occurrence
open OAI.Algorithms.SubexponentialSAT.BitProgram

/-- One marker per nonempty copy group, not one per literal occurrence. -/
def markers (n : Nat) (f : GIR.CNF.Formula) : List Bool :=
  (((List.range n).map (copyGroup (reduce n f).originals)).filter
    (fun g => !g.isEmpty)).map (fun _ => true)

private theorem map_true (xs : List α) : xs.map (fun _ => true) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, List.replicate_succ]

private theorem nonempty_group (orig : List Nat) (v : Nat) :
    (!(copyGroup orig v).isEmpty) = orig.contains v := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    cases hg : copyGroup orig v with
    | nil => simp [hg] at h
    | cons j js =>
      have hj : j ∈ copyGroup orig v := by simp [hg]
      obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.mp ((mem_copyGroup orig v j).mp hj)
      exact List.contains_iff_mem.mpr (List.mem_iff_getElem.mpr ⟨j, hj, hv⟩)
  · intro h
    obtain ⟨j, hj, hv⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp h)
    have hm : j ∈ copyGroup orig v := (mem_copyGroup orig v j).mpr
      (List.getElem?_eq_some_iff.mpr ⟨hj, hv⟩)
    cases hg : copyGroup orig v with
    | nil => simp [hg] at hm
    | cons _ _ => simp

private theorem partition_length (p : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter fun v => !p v).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem markers_replicate (n : Nat) (f : GIR.CNF.Formula) :
    markers n f = List.replicate (markers n f).length true := by
  unfold markers
  rw [map_true, List.length_replicate]

/-- The exact group scan agrees with the existing proved unused count. -/
theorem markers_partition (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (markers n f).length + (reduce n f).unused = n := by
  let orig := (reduce n f).originals
  have h := partition_length (fun v => orig.contains v) (List.range n)
  change ((List.range n).filter (fun v => orig.contains v)).length +
    (freeVariables n orig).length = (List.range n).length at h
  rw [reduce_unused_exact n f hv, List.length_range] at h
  simpa [markers, List.filter_map, Function.comp_def, nonempty_group, orig] using h

/-- The actual unused header is returned by the cancellation program, not
by an uncharged subtraction on arbitrary-size naturals. -/
theorem header_runs (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true)
    (c : UnusedHeaderMachine.Config) (a b : List Bool)
    (hp : c.pc = some 0) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = markers n f ++ false :: b) :
    ∃ d : UnusedHeaderMachine.Config,
      Trace UnusedHeaderMachine.program (6*(markers n f).length+6) c d ∧ d.pc = none ∧
      d.stacks 0 = List.replicate (reduce n f).unused true ++ false :: a ∧
      d.stacks 1 = b ∧ d.regs 2 = true := by
  have hm := markers_partition n f hv
  have hl : (markers n f).length ≤ n := by omega
  rw [markers_replicate n f] at hu
  obtain ⟨d, ht, hhalt, hout, hs, hok⟩ := UnusedHeaderMachine.program_runs n
    (markers n f).length c a b hl hp ha hu
  have he : n - (markers n f).length = (reduce n f).unused := by omega
  rw [he] at hout
  exact ⟨d, ht, hhalt, hout, hs, hok⟩

/-- Both checked source programs' budgets add to 6*n+14. This does not
charge inter-program routing, header construction, or signed subtraction. -/
theorem two_stage_budget (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true) :
    (6*(markers n f).length+6) + (6*(reduce n f).unused+8) = 6*n+14 := by
  have := markers_partition n f hv
  omega

/-- The two actual traces agree on the intervening header. This explicit
configuration wiring is a specification for relocation, not a third
machine command or a claim that inter-call routing is free. -/
def shiftInput (header w : List Bool) : MultiplicityMachine.Config :=
  ⟨some 0, fun _ => false, fun i => if i = 0 then header else w⟩

theorem two_stage_runs (n : Nat) (f : GIR.CNF.Formula) (hv : validInput n f = true)
    (c : UnusedHeaderMachine.Config) (a b w : List Bool)
    (hp : c.pc = some 0) (ha : c.stacks 0 = List.replicate n true ++ false :: a)
    (hu : c.stacks 1 = markers n f ++ false :: b) (hw : w ≠ []) :
    ∃ d : UnusedHeaderMachine.Config, ∃ e : MultiplicityMachine.Config,
      Trace UnusedHeaderMachine.program (6*(markers n f).length+6) c d ∧
      d.pc = none ∧ d.regs 2 = true ∧ d.stacks 1 = b ∧
      RunsIn MultiplicityMachine.program (6*(reduce n f).unused+8)
        (shiftInput (d.stacks 0) w) e ∧ e.pc = none ∧ e.regs 1 = true ∧
      e.stacks 0 = a ∧
      e.stacks 1 = (if w == [false] then w else List.replicate (reduce n f).unused false ++ w) := by
  obtain ⟨d, ht, hd, hh, hs, hf⟩ := header_runs n f hv c a b hp ha hu
  obtain ⟨e, he, eh, es, ew, ef⟩ := MultiplicityMachine.program_runs_linear
    (reduce n f).unused (shiftInput (d.stacks 0) w) w a (by rfl)
    (by simpa [shiftInput] using hh) (by rfl) hw
  exact ⟨d, e, ht, hd, hf, hs, he, eh, ef, es, ew⟩

example : markers 4 [[(1,true),(1,false)],[(3,true)]] = [true,true] := by decide
example : markers 3 [] = [] := by decide
example : markers 3 [[(0,true),(1,true),(2,true)]] = [true,true,true] := by decide

#print axioms markers_replicate
#print axioms markers_partition
#print axioms header_runs
#print axioms two_stage_budget
#print axioms two_stage_runs
end GIR.Complexity.UnusedHeaderBoundary
