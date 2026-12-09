import GIR.Complexity.Machine.RegisterDFSCore
import GIR.Complexity.Machine.RegisterDFSProducerLayout
import GIR.Complexity.Machine.RegisterDFSLayout

/-! Measured physical producer frame, independently of formula semantics.
A fixed producer may access the named input/output ports and its own
scratch bank, but not the occurrence marker or the DFS frontier. The
three shared parameter words are explicitly restored by its receipt. -/
namespace GIR.Complexity.RegisterDFS
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

def producerSlot {S : Nat} (h : 6 ≤ S) (i : Fin 6) : Fin S :=
  Fin.castLE h i

@[simp] theorem producer_slot0 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 0) = 95 := rfl
@[simp] theorem producer_slot1 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 1) = 66 := rfl
@[simp] theorem producer_slot2 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 2) = 259 := rfl
@[simp] theorem producer_slot3 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 3) = 264 := rfl
@[simp] theorem producer_slot4 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 4) = 267 := rfl
@[simp] theorem producer_slot5 {S : Nat} (h : 6 ≤ S) (hS : S ≤ 156) :
    producerStackWindow S hS (producerSlot h 5) = 263 := rfl

def localProducer {R r S l : Nat} (p : Program r S l)
    (reg : Fin r ↪ Fin R) (hS : S ≤ 156) : Code R :=
  .call (ProgramLinking.liftProgram p reg (producerStackWindow S hS))

/-- The local halted trace is the actual wide call. The local result word
and parameter restoration determine the global output and persistent
frame, including every high stack except the designated result. -/
theorem producer_call_frame {R r S l t B : Nat}
    (hmin : 6 ≤ S) (hmax : S ≤ 156) (p : Program r S l)
    (reg : Fin r ↪ Fin R) (d : Data R) (b : StructuredProgram.State r S)
    (word : List Bool)
    (ht : Trace p t ((projectState reg (producerStackWindow S hmax) d).withPC
      (some p.entry)) (b.withPC none))
    (hprefix : ∀ j q, j ≤ t → Trace p j
      ((projectState reg (producerStackWindow S hmax) d).withPC (some p.entry)) q →
      ∀ i, (q.stacks i).length ≤ B)
    (hbound : ∀ i, (d.stacks i).length ≤ B)
    (hout : b.stacks (producerSlot hmin 5) = word)
    (hparams : ∀ i ∈ ([producerSlot hmin 2,producerSlot hmin 3,producerSlot hmin 4] : List (Fin S)),
      b.stacks i = (projectState reg (producerStackWindow S hmax) d).stacks i) :
    ∃ e, BoundedEval (localProducer p reg hmax) t d e B ∧
      e.stacks 263 = word ∧ e.stacks 86 = d.stacks 86 ∧
      (∀ i : Fin 1220, 256 ≤ i.val → i ≠ 263 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin R, (¬ ∃ j, reg j = i) → e.regs i = d.regs i) := by
  let ports := producerStackWindow S hmax
  let e := embedState reg ports d b
  have he : BoundedEval (localProducer p reg hmax) t d e B :=
    bounded_call p reg ports d b ht hprefix hbound
  refine ⟨e,he,?_,?_,?_,?_⟩
  · rw [← show ports (producerSlot hmin 5) = 263 from producer_slot5 hmin hmax]
    exact (embedState_stack reg ports d b ports.injective _).trans hout
  · apply embedState_stack_frame
    rintro ⟨i,hi⟩
    exact producerStackWindow_marker hmax i hi
  · intro i hi hne
    by_cases hex : ∃ j, ports j = i
    · obtain ⟨j,rfl⟩ := hex
      rw [show e.stacks (ports j) = b.stacks j from
        embedState_stack reg ports d b ports.injective j]
      change b.stacks j = (projectState reg ports d).stacks j
      apply hparams j
      rcases producerStackWindow_range hmax j with hlow | h2 | h3 | h4 | h5
      · exact (Nat.not_lt_of_ge hi hlow).elim
      · have hj := ports.injective (h2.trans (producer_slot2 hmin hmax).symm)
        simp [hj]
      · have hj := ports.injective (h3.trans (producer_slot3 hmin hmax).symm)
        simp [hj]
      · have hj := ports.injective (h4.trans (producer_slot4 hmin hmax).symm)
        simp [hj]
      · exact (hne h5).elim
    · exact embedState_stack_frame reg ports d b i hex
  · intro i hi
    exact embedState_register_frame reg ports d b i hi

/-- When the integration register bank is used, all controller registers
are physically out of reach, including on the selected branch's return. -/
theorem integration_register_frame {S : Nat} (hS : S ≤ 156)
    (d : Data 256) (b : StructuredProgram.State 145 S) (i : Fin 80) :
    (embedState producerRegs (producerStackWindow S hS) d b).regs (controllerRegs i) =
      d.regs (controllerRegs i) := by
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  exact integration_disjoint i j hj.symm

#print axioms producer_call_frame
#print axioms integration_register_frame
end GIR.Complexity.RegisterDFS
