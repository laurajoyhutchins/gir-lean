import GIR.Complexity.Machine.ProducerFieldLoader

/-! Measured clearing of a fixed workspace, including its selected control registers.
The cost is charged to the actual incoming scratch words. -/
namespace GIR.Complexity.ProducerWorkspaceReset
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def setFalse {r s : Nat} : List (Fin r) → Cmd r s
  | [] => .base .skip
  | i::is => .seq (RecordPrograms.atom (.set i false)) (setFalse is)

theorem setFalse_eval {r s : Nat} (is : List (Fin r)) (a : State r s) :
    ∃ b, Eval (setFalse is) is.length a b ∧ b.stacks = a.stacks ∧
      ∀ j : Fin r, b.regs j = if j ∈ is then false else a.regs j := by
  induction is generalizing a with
  | nil => exact ⟨a,.base (.skip _),rfl,by intro j; rfl⟩
  | cons i is ih =>
    let c : State r s := ⟨Function.update a.regs i false,a.stacks⟩
    have hc : Eval (RecordPrograms.atom (.set i false)) 1 a c := .base (.atom _ _)
    obtain ⟨b,hb,hs,hr⟩ := ih c
    refine ⟨b,?_,hs,?_⟩
    · rw [show (i::is).length = 1+is.length by simp; omega]
      exact hc.seq hb
    · intro j
      rw [hr]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases hji : j = i <;> simp [c,hj,hji]

def command {r s : Nat} (value present : Fin r) (ports : List (Fin s)) (registers : List (Fin r)) : Cmd r s :=
  .seq (ProducerFieldLoader.clearMany value present ports) (setFalse registers)

def allowance {r s : Nat} (ports : List (Fin s)) (registers : List (Fin r)) (a : State r s) : Nat :=
  (ports.map (fun i => 2*(a.stacks i).length+3)).sum + registers.length

theorem command_eval {r s : Nat} (value present : Fin r)
    (ports : List (Fin s)) (registers : List (Fin r)) (a : State r s) :
    ∃ n b, Eval (command value present ports registers) n a b ∧
      n ≤ allowance ports registers a ∧
      (∀ i : Fin s, b.stacks i = if i ∈ ports then [] else a.stacks i) ∧
      (∀ j ∈ registers, b.regs j = false) ∧
      (∀ j : Fin r, j ∉ registers → j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  obtain ⟨n,c,hc,hn,hcs,hcr⟩ := ProducerFieldLoader.clearMany_eval value present ports a
  obtain ⟨b,hb,hbs,hbr⟩ := setFalse_eval registers c
  refine ⟨n+registers.length,b,hc.seq hb,?_,?_,?_,?_⟩
  · unfold allowance; omega
  · intro i
    rw [hbs,hcs,ProducerFieldLoader.clearManyStacks_apply]
  · intro j hj; rw [hbr]; simp [hj]
  · intro j hj hv hp; rw [hbr]; simpa [hj] using hcr j hv hp

/-- Uniform cleanup charge for any selected list of scratch ports.
Only these ports enter the allowance, never the unread input or output. -/
theorem clearCost_le {r s : Nat} (ports : List (Fin s)) (a : State r s) (L : Nat)
    (h : ∀ i ∈ ports, (a.stacks i).length ≤ L) :
    (ports.map (fun i => 2*(a.stacks i).length+3)).sum ≤ ports.length*(2*L+3) := by
  induction ports with
  | nil => simp
  | cons i is ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

#print axioms clearCost_le
#print axioms setFalse_eval
#print axioms command_eval
end GIR.Complexity.ProducerWorkspaceReset
