import GIR.Complexity.Machine.ProducerFieldLoader
import GIR.Complexity.Machine.ProducerFrameMachine
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames

/-! Shared physical archive relocation. Two reversals preserve the exact
forward encoding; a single reversal loads a parser payload. -/
namespace GIR.Complexity.ArchiveTransfer
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def reverse {r s : Nat} (src dst : Fin s) (value present : Fin r) : Cmd r s :=
  .call (StackRoutines.transferProgram src dst value present)

theorem reverse_eval {r s : Nat} (src dst : Fin s) (value present : Fin r)
    (hne : src ≠ dst) (hvp : value ≠ present)
    (a : State r s) (bits : List Bool) (hsrc : a.stacks src = bits.reverse)
    (hdst : a.stacks dst = []) :
    ∃ b, Eval (reverse src dst value present) (3*bits.length+3) a b ∧
      b.stacks src = [] ∧ b.stacks dst = bits ∧
      (∀ i, i ≠ src → i ≠ dst → b.stacks i = a.stacks i) ∧
      (∀ j, j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  let b : State r s := ⟨readRegs a.regs value present none,
    StackRoutines.transferStacks src dst a.stacks⟩
  have ht := ListRegisterProgram.transfer_run src dst value present hne hvp a.regs a.stacks
  have hlen : (a.stacks src).length = bits.length := by rw [hsrc,List.length_reverse]
  refine ⟨b,?_,?_,?_,?_,?_⟩
  · rw [← hlen]
    exact .call _ ht
  · change (StackRoutines.transferStacks src dst a.stacks) src = []
    simp [StackRoutines.transferStacks,hne]
  · change (StackRoutines.transferStacks src dst a.stacks) dst = bits
    rw [StackRoutines.transferStacks_dst,hsrc,hdst,List.reverse_reverse,List.append_nil]
  · exact fun i hi hj => StackRoutines.transferStacks_frame src dst i a.stacks hi hj
  · exact fun j hi hj => StackRoutines.readRegs_frame a.regs value present j none hi hj

def forward {r s : Nat} (src tmp dst : Fin s) (value present : Fin r) : Cmd r s :=
  .seq (reverse src tmp value present) (reverse tmp dst value present)

theorem forward_eval {r s : Nat} (src tmp dst : Fin s) (value present : Fin r)
    (hst : src ≠ tmp) (hsd : src ≠ dst) (htd : tmp ≠ dst) (hvp : value ≠ present)
    (a : State r s) (bits : List Bool) (hsrc : a.stacks src = bits)
    (htmp : a.stacks tmp = []) (hdst : a.stacks dst = []) :
    ∃ b, Eval (forward src tmp dst value present) (6*bits.length+6) a b ∧
      b.stacks src = [] ∧ b.stacks tmp = [] ∧ b.stacks dst = bits ∧
      (∀ i, i ≠ src → i ≠ tmp → i ≠ dst → b.stacks i = a.stacks i) ∧
      (∀ j, j ≠ value → j ≠ present → b.regs j = a.regs j) := by
  obtain ⟨c,hc,hcs,hct,hcf,hcr⟩ :=
    reverse_eval src tmp value present hst hvp a bits.reverse
      (by simpa using hsrc) htmp
  obtain ⟨b,hb,hbt,hbd,hbf,hbr⟩ :=
    reverse_eval tmp dst value present htd hvp c bits hct
      ((hcf dst hsd.symm htd.symm).trans hdst)
  refine ⟨b,?_,(hbf src hst hsd).trans hcs,hbt,hbd,?_,?_⟩
  · have he := hc.seq hb
    simp only [List.length_reverse] at he
    simpa only [forward,show 3*bits.length+3+(3*bits.length+3)=6*bits.length+6 by omega] using he
  · intro i hs ht hd
    exact (hbf i ht hd).trans (hcf i hs ht)
  · intro j hv hp
    exact (hbr j hv hp).trans (hcr j hv hp)


open ProgramEncoding
open SubexpNormalizeProgram (filterState reverseRecordsCmd reverseRecords_eval reverseRecords_budget)

/-- Restore a reverse-cons collector at a caller-chosen physical source and
destination. The existing qualified record reversal is lifted once. Every
unmapped stack/register is framed by the shared embedState theorems. -/
theorem restoreRecords_eval {r s : Nat} (regs : Fin 3 → Fin r)
    (ports : Fin 4 → Fin s) (hr : Function.Injective regs) (hs : Function.Injective ports)
    (a : State r s) (records : List (List Bool)) (suffix work : List Bool)
    (v p f : Bool)
    (hstart : projectState regs ports a =
      filterState v p f (encodeRecords records.reverse++suffix) work (encodeRecords []) []) :
    ∃ n, n ≤ 10*(encodeRecords records).length+1 ∧
      Eval (liftCommand reverseRecordsCmd 0 2 regs ports) n a
        (embedState regs ports a (filterState false true false suffix work
          (encodeRecords records) [])) := by
  obtain ⟨n,hn,he⟩ := reverseRecords_eval records.reverse [] suffix work v p f
  simp only [List.reverse_reverse,List.append_nil] at he
  rw [← hstart] at he
  have hrun := eval_liftCommand_from_state reverseRecordsCmd 0 2 regs ports a hr hs he
  have hlen := encodeRecords_length records
  rw [reverseRecords_budget] at hn
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse] at hn
  exact ⟨n+1,by omega,hrun⟩

#print axioms restoreRecords_eval

#print axioms reverse_eval
#print axioms forward_eval
end GIR.Complexity.ArchiveTransfer
