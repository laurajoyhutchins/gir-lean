import GIR.Complexity.Machine.RetrievalTerm

/-! A forward canonical term is consumed, reversed and conditionally
emitted into the actual encoded polynomial record list. The guard is a
physical register. In particular an absent retrieval sign word means
zero and must not emit a zero term. No host-side list construction. -/
namespace GIR.Complexity.RetrievalFactorEmission
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open SubexpNormalizeProgram (filterState emitIfSelected emitIfSelectedSteps
  emitIfSelected_eval emitIfSelected_steps_le)

abbrev Data := StructuredProgram.State 3 4
abbrev Code := Cmd 3 4

def reversePayload : Code := .call (StackRoutines.transferProgram 0 3 0 1)
def command : Code := .seq reversePayload emitIfSelected

def consIf (keep : Bool) (bits : List Bool) (acc : List (List Bool)) :
    List (List Bool) := if keep then bits::acc else acc

theorem reverse_eval (v p keep : Bool) (bits work out : List Bool) :
    Eval reversePayload (3*bits.length+3)
      (filterState v p keep bits work out [])
      (filterState false false keep [] work out bits.reverse) := by
  let d := filterState v p keep bits work out []
  have h := ListRegisterProgram.transfer_run (r:=3) (s:=4) 0 3 0 1
    (by decide) (by decide) d.regs d.stacks
  have he : (⟨readRegs d.regs 0 1 none,
      StackRoutines.transferStacks 0 3 d.stacks⟩ : Data) =
      filterState false false keep [] work out bits.reverse := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> first | rfl | simp [d,StackRoutines.transferStacks,filterState,SubexpPostfixControl.quadruple]
  have hlen : (d.stacks 0).length = bits.length := rfl
  rw [hlen] at h
  have h' : Eval reversePayload (3*bits.length+3) d
      ⟨readRegs d.regs 0 1 none, StackRoutines.transferStacks 0 3 d.stacks⟩ :=
    .call _ h
  rw [he] at h'
  exact h'

theorem command_eval (v p keep : Bool) (bits work : List Bool)
    (acc : List (List Bool)) :
    ∃ t ≤ 8*bits.length+15, Eval command t
      (filterState v p keep bits work (encodeRecords acc) [])
      (filterState false true false [] work
        (encodeRecords (consIf keep bits acc)) []) := by
  have hr := reverse_eval v p keep bits work (encodeRecords acc)
  have he := emitIfSelected_eval keep bits [] work (encodeRecords acc) false false
  have henc : (if keep then true :: (Encoding.frame bits ++ encodeRecords acc)
      else encodeRecords acc) = encodeRecords (consIf keep bits acc) := by
    cases keep <;> rfl
  rw [henc] at he
  have ht := emitIfSelected_steps_le keep bits
  exact ⟨3*bits.length+3+emitIfSelectedSteps keep bits,by omega,hr.seq he⟩

#print axioms reverse_eval
#print axioms command_eval
end GIR.Complexity.RetrievalFactorEmission
