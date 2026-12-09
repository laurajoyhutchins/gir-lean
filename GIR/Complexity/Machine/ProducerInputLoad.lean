import GIR.Complexity.Machine.ProducerControl
import GIR.Complexity.Machine.RetrievalCursorReload

/-! Physical archive loading at the producer/controller boundary.
The source archive is a stack word, not a semantic parameter of the
program. Cleanup of the previous destination is charged on every load. -/
namespace GIR.Complexity.ProducerInputLoad
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
open ProducerControl

abbrev Data := State 280 224
abbrev Code := Cmd 280 224

def load (src dst : Fin 224) : Code :=
  RetrievalCursorReload.reload src dst 223 274 275

theorem load_eval (src dst : Fin 224)
    (hsd : src ≠ dst) (hst : src ≠ 223) (htd : (223 : Fin 224) ≠ dst)
    (d : Data) (htmp : d.stacks 223 = []) :
    ∃ e, Eval (load src dst)
      (2*(d.stacks dst).length+7*(d.stacks src).length+8) d e ∧
      e.stacks dst = d.stacks src ∧
      (∀ i, i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  obtain ⟨e,he,hs,hr⟩ := RetrievalCursorReload.reload_eval
    src dst 223 274 275 hsd hst htd (by decide) d htmp
  refine ⟨e,he,?_,?_,?_⟩
  · simp [hs]
  · intro i hi
    simp [hs,hi]
  · intro i hi hj
    simp [hr,readRegs,hi,hj]

/-- Copy the preserved prepared polynomial width to the signed-row
width archive. This is independent of the cluster assignment width. -/
def clusterWidth : Code := load 222 112

theorem clusterWidth_eval (W : Nat) (d : Data)
    (hw : d.stacks 222 = List.replicate W true) (htmp : d.stacks 223 = []) :
    ∃ e, Eval clusterWidth (2*(d.stacks 112).length+7*W+8) d e ∧
      e.stacks 112 = List.replicate W true ∧
      (∀ i, i ≠ 112 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  obtain ⟨e,he,hd,hf,hr⟩ := load_eval 222 112 (by decide) (by decide) (by decide) d htmp
  rw [hw,List.length_replicate] at he
  exact ⟨e,he,hd.trans hw,hf,hr⟩

/-- All assignments are enumerated by giving the mask controller a cap
equal to its runtime width. The actual width stack is preserved. -/
def assignmentCap : Code := load 209 210

theorem assignmentCap_eval (W : Nat) (d : Data)
    (hw : d.stacks 209 = List.replicate W true) (htmp : d.stacks 223 = []) :
    ∃ e, Eval assignmentCap (2*(d.stacks 210).length+7*W+8) d e ∧
      e.stacks 209 = List.replicate W true ∧
      e.stacks 210 = List.replicate W true ∧
      (∀ i, i ≠ 210 → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  obtain ⟨e,he,hd,hf,hr⟩ := load_eval 209 210 (by decide) (by decide) (by decide) d htmp
  rw [hw,List.length_replicate] at he
  exact ⟨e,he,(hf 209 (by decide)).trans hw,hd.trans hw,hf,hr⟩

/-- A preserving load of an already physically generated radix archive.
The proof identifies the exact word consumed by the choices controller,
including the zero delimiters, and does not assume a free serialization. -/
theorem radix_eval (src dst : Fin 224) (radices : List Nat)
    (hsd : src ≠ dst) (hst : src ≠ 223) (htd : (223 : Fin 224) ≠ dst)
    (d : Data) (hs : d.stacks src = radixWords radices) (htmp : d.stacks 223 = []) :
    ∃ e, Eval (load src dst)
      (2*(d.stacks dst).length+7*(radixWords radices).length+8) d e ∧
      e.stacks dst = radixWords radices ∧ e.stacks src = radixWords radices ∧
      (∀ i, i ≠ dst → e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 274 → i ≠ 275 → e.regs i = d.regs i) := by
  obtain ⟨e,he,hd,hf,hr⟩ := load_eval src dst hsd hst htd d htmp
  rw [hs] at he
  exact ⟨e,he,hd.trans hs,(hf src hsd).trans hs,hf,hr⟩

#print axioms load_eval
#print axioms clusterWidth_eval
#print axioms assignmentCap_eval
#print axioms radix_eval
end GIR.Complexity.ProducerInputLoad
