import GIR.Complexity.Machine.RegisterDFSCore
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSBoundarySpace

/-! Physical cleanup independent of the selector and producer. The fixed
port table and nonallocating clear routine are inherited unchanged from
the pinned vendor implementation. -/
namespace GIR.Complexity.LeafCleanup
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open GIR.Complexity.RegisterDFS (BoundedEval)

abbrev Data := RegisterDFS.Data 80
abbrev Code := RegisterDFS.Code 80

def clearPort (port : Fin 1220) : Code :=
  .call (StackRoutines.clearProgram port 0 1)

/-- The finite list is part of the instruction table, never a stored work list. -/
def clearPorts : List (Fin 1220) → Code
  | [] => .base .skip
  | port :: rest => .seq (clearPort port) (clearPorts rest)

private opaque lowPortsWrapped :
    {ports : List (Fin 1220) //
      ports = (List.finRange 256).map (Fin.castLE (by decide : 256 ≤ 1220))} :=
  ⟨(List.finRange 256).map (Fin.castLE (by decide : 256 ≤ 1220)), rfl⟩

/-- The fixed low-workspace ports, kept opaque to avoid reducing the entire
256-element instruction table during routine typeclass and theorem checking. -/
def lowPorts : List (Fin 1220) := lowPortsWrapped.1

theorem lowPorts_eq :
    lowPorts = (List.finRange 256).map (Fin.castLE (by decide : 256 ≤ 1220)) :=
  lowPortsWrapped.2


theorem mem_lowPorts (i : Fin 1220) : i ∈ lowPorts ↔ i.val < 256 := by
  rw [lowPorts_eq]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩

theorem clearPort_eval (port : Fin 1220) (d : Data) :
    Eval (clearPort port) (2 * (d.stacks port).length + 3) d
      ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩ :=
  Eval.call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

theorem clearPorts_eval (ports : List (Fin 1220)) (d : Data) (bound : ℕ)
    (hbound : ∀ i, (d.stacks i).length ≤ bound) :
    ∃ t ≤ (2 * bound + 3) * ports.length, ∃ e,
      Eval (clearPorts ports) t d e ∧
      (∀ i ∈ ports, e.stacks i = []) ∧
      (∀ i, i ∉ ports → e.stacks i = d.stacks i) ∧
      (∀ i, (e.stacks i).length ≤ bound) := by
  induction ports generalizing d with
  | nil => exact ⟨0, by simp, d, .base (.skip d), by simp, by simp, hbound⟩
  | cons port rest ih =>
    let a : Data := ⟨readRegs d.regs 0 1 none, StackRoutines.clearStacks port d.stacks⟩
    have habound : ∀ i, (a.stacks i).length ≤ bound := by
      intro i
      by_cases hi : i = port
      · subst i
        simp [a, StackRoutines.clearStacks]
      · simpa [a, StackRoutines.clearStacks, hi] using hbound i
    obtain ⟨t, ht, e, he, hclear, hframe, hbe⟩ := ih a habound
    refine ⟨2 * (d.stacks port).length + 3 + t, ?_, e,
      (clearPort_eval port d).seq he, ?_, ?_, hbe⟩
    · have hd := hbound port
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · intro i hi
      rcases List.mem_cons.mp hi with hi | hi
      · subst i
        by_cases hp : port ∈ rest
        · exact hclear port hp
        · rw [hframe port hp]
          simp [a, StackRoutines.clearStacks]
      · exact hclear i hi
    · intro i hi
      have hir : i ∉ rest := fun hir => hi (List.mem_cons_of_mem _ hir)
      have hip : i ≠ port := fun heq => hi (by simp [heq])
      rw [hframe i hir]
      simp [a, StackRoutines.clearStacks, hip]

theorem clearPort_space (port : Fin 1220) {steps bound : ℕ} {a b : Data}
    (he : Eval (clearPort port) steps a b)
    (hstart : ∀ i, (a.stacks i).length ≤ bound) :
    ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace (compiled (clearPort port) 256 256) prefixSteps
        (a.withPC (some (compiled (clearPort port) 256 256).entry)) c →
      ∀ i, (c.stacks i).length ≤ bound := by
  cases he with
  | call p htrace =>
      apply StructuredSpace.call_stack_bound (StackRoutines.clearProgram port 0 1)
        (compiled (clearPort port) 256 256) (siteAddress (clearPort port))
        (exitAddress (clearPort port)) (compiled_site (clearPort port) 256 256) htrace
      intro prefixSteps c _ hc i
      exact (SparseDFSBoundarySpace.clearProgram_stack_length_le port 0 1 hc i).trans
        (hstart i)

/-- Sequential clearing keeps the same bound, including during every pop
and return jump. The finite list length never multiplies the space bound. -/
theorem clearPorts_space (ports : List (Fin 1220)) {steps bound : ℕ} {a b : Data}
    (he : Eval (clearPorts ports) steps a b)
    (hstart : ∀ i, (a.stacks i).length ≤ bound) :
    ∀ prefixSteps c, prefixSteps ≤ steps →
      Trace (compiled (clearPorts ports) 256 256) prefixSteps
        (a.withPC (some (compiled (clearPorts ports) 256 256).entry)) c →
      ∀ i, (c.stacks i).length ≤ bound := by
  induction ports generalizing steps a b with
  | nil =>
      cases he with
      | base h =>
          cases h with
          | skip =>
              intro prefixSteps c hp hc
              have hz : prefixSteps = 0 := by omega
              subst prefixSteps
              cases hc
              exact hstart
  | cons port rest ih =>
      cases he with
      | seq first second =>
          have hfirst := clearPort_space port first hstart
          have hmiddle := hfirst _ _ le_rfl (compiled_trace first 256 256)
          exact StructuredSpace.sequence_stack_bound first second 256 256 hfirst
            (ih second hmiddle) (compiled (clearPorts (port :: rest)) 256 256)
            (siteAddress (clearPorts (port :: rest)))
            (exitAddress (clearPorts (port :: rest))) (compiled_site (clearPorts (port :: rest)) 256 256)


theorem clearPorts_bounded (ports : List (Fin 1220)) (d : Data) (bound : Nat)
    (hbound : ∀ i, (d.stacks i).length ≤ bound) :
    ∃ t ≤ (2*bound+3)*ports.length, ∃ e,
      BoundedEval (clearPorts ports) t d e bound ∧
      (∀ i ∈ ports, e.stacks i = []) ∧
      (∀ i, i ∉ ports → e.stacks i = d.stacks i) := by
  obtain ⟨t,ht,e,he,hclear,hframe,_⟩ := clearPorts_eval ports d bound hbound
  exact ⟨t,ht,e,⟨he,clearPorts_space ports he hbound⟩,hclear,hframe⟩

#print axioms clearPorts_bounded
end GIR.Complexity.LeafCleanup
