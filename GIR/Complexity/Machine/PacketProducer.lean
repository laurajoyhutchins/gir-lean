import GIR.Complexity.Machine.ArchiveTransfer
import GIR.Complexity.Machine.ProducerWorkspaceReset
import GIR.Complexity.Machine.RetrievalCandidateWorkspace

/-! A measured packet producer with arbitrary finite local dimensions.
Only the packet input/output ports are specified by the caller.
The enclosing record parser has its own disjoint ports. The result is
delivered as a reverse word, and all local stacks are cleared. -/
namespace GIR.Complexity.PacketProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

abbrev Data (r s : Nat) := StructuredProgram.State (r+6) (s+3)
abbrev Code (r s : Nat) := Cmd (r+6) (s+3)
def localRegs (r : Nat) : Fin r → Fin (r+6) := Fin.castAdd 6
def localStacks (s : Nat) : Fin s → Fin (s+3) := Fin.castAdd 3
def source (s : Nat) : Fin (s+3) := ⟨s,by omega⟩
def payload (s : Nat) : Fin (s+3) := ⟨s+1,by omega⟩
def value (r : Nat) : Fin (r+6) := ⟨r,by omega⟩
def present (r : Nat) : Fin (r+6) := ⟨r+1,by omega⟩
def tag (r : Nat) : Fin (r+6) := ⟨r+3,by omega⟩
def recordPresent (r : Nat) : Fin (r+6) := ⟨r+4,by omega⟩
def found (r : Nat) : Fin (r+6) := ⟨r+5,by omega⟩

theorem localRegs_inj (r : Nat) : Function.Injective (localRegs r) :=
  Fin.castAdd_injective r 6
theorem localStacks_inj (s : Nat) : Function.Injective (localStacks s) :=
  Fin.castAdd_injective s 3
theorem local_ne_external {s : Nat} (i : Fin s) (j : Fin (s+3))
    (hj : s ≤ j.val) : localStacks s i ≠ j := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  change i.val = j.val at he
  omega
theorem value_ne_present (r : Nat) : value r ≠ present r := by
  intro h
  have he := congrArg Fin.val h
  change r = r+1 at he
  omega

def outer (r s : Nat) : RecordPrograms.Ports (r+6) (s+3) where
  source := source s
  payload := payload s
  tag := tag r
  present := recordPresent r
  found := found r
  tag_ne_present := by intro h; have he := congrArg Fin.val h; change r+3 = r+4 at he; omega
  found_ne_tag := by intro h; have he := congrArg Fin.val h; change r+5 = r+3 at he; omega
  found_ne_present := by intro h; have he := congrArg Fin.val h; change r+5 = r+4 at he; omega
  source_ne_payload := by intro h; have he := congrArg Fin.val h; change s = s+1 at he; omega

def privatePorts (s : Nat) : List (Fin (s+3)) := (List.finRange s).map (localStacks s)
theorem privatePorts_mem (s : Nat) (i : Fin (s+3)) : i ∈ privatePorts s ↔ i.val < s := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · intro h
    exact List.mem_map.mpr ⟨⟨i.val,h⟩,by simp,Fin.ext rfl⟩

def clean {r s : Nat} (a : Data r s) : Prop :=
  ∀ i : Fin s, a.stacks (localStacks s i) = []

def command {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s) : Code r s :=
  .seq (ArchiveTransfer.reverse (payload s) (localStacks s inputPort) (value r) (present r))
    (.seq (liftCommand kernel inputPort outputPort (localRegs r) (localStacks s))
      (.seq (ArchiveTransfer.reverse (localStacks s outputPort) (payload s) (value r) (present r))
        (ProducerFieldLoader.clearMany (value r) (present r) (privatePorts s))))

def allowance (s : Nat) (input output : List Bool) (T : Nat) : Nat :=
  3*input.length+3+(T+1)+(3*output.length+3)+s*(2*(input.length+T+1)+3)

theorem command_eval {r s : Nat} (kernel : Cmd r s) (inputPort outputPort : Fin s)
    (input output : List Bool) (T : Nat) (a : Data r s)
    (hclean : clean a) (hpacket : a.stacks (payload s) = input.reverse)
    (hfactor : ∀ b : State r s, b.stacks inputPort = input →
      (∀ i : Fin s, i ≠ inputPort → b.stacks i = []) →
      ∃ t c, Eval kernel t b c ∧ t ≤ T ∧ c.stacks outputPort = output) :
    ∃ n b, Eval (command kernel inputPort outputPort) n a b ∧
      n ≤ allowance s input output T ∧ clean b ∧
      b.stacks (payload s) = output.reverse ∧
      (∀ i : Fin (s+3), s ≤ i.val → i ≠ payload s → b.stacks i = a.stacks i) ∧
      (∀ j : Fin (r+6), r+3 ≤ j.val → b.regs j = a.regs j) := by
  have hpay (i : Fin s) : localStacks s i ≠ payload s :=
    local_ne_external i _ (by change s ≤ s+1; omega)
  obtain ⟨c,hc,hcPay,hcInput,hcf,hcr⟩ :=
    ArchiveTransfer.reverse_eval (payload s) (localStacks s inputPort) (value r) (present r)
      (hpay inputPort).symm (value_ne_present r) a input hpacket (hclean inputPort)
  let localState := projectState (localRegs r) (localStacks s) c
  have hlocal : ∀ i : Fin s, i ≠ inputPort → localState.stacks i = [] := by
    intro i hi
    exact (hcf (localStacks s i) (hpay i)
      (fun h => hi (localStacks_inj s h))).trans (hclean i)
  obtain ⟨t,z,hz,ht,hout⟩ := hfactor localState hcInput hlocal
  let e := embedState (localRegs r) (localStacks s) c z
  have he := eval_liftCommand_from_state kernel inputPort outputPort
    (localRegs r) (localStacks s) c (localRegs_inj r) (localStacks_inj s) hz
  have hfstack (i : Fin (s+3)) (hi : s ≤ i.val) : e.stacks i = c.stacks i := by
    apply embedState_stack_frame (localRegs r) (localStacks s) c z i
    rintro ⟨j,hj⟩
    exact local_ne_external j i hi hj
  have hfreg (i : Fin (r+6)) (hi : r ≤ i.val) : e.regs i = c.regs i := by
    apply embedState_register_frame (localRegs r) (localStacks s) c z i
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    have hj' := j.isLt
    change j.val = i.val at h
    omega
  have heout : e.stacks (localStacks s outputPort) = output :=
    (embedState_stack (localRegs r) (localStacks s) c z (localStacks_inj s) outputPort).trans hout
  obtain ⟨u,hu,huOut,huPay,huf,hur⟩ :=
    ArchiveTransfer.reverse_eval (localStacks s outputPort) (payload s) (value r) (present r)
      (hpay outputPort) (value_ne_present r) e output.reverse (by simpa using heout)
      ((hfstack (payload s) (by change s ≤ s+1; omega)).trans hcPay)
  obtain ⟨w,b,hb,hw,hbs,hbr⟩ :=
    ProducerFieldLoader.clearMany_eval (value r) (present r) (privatePorts s) u
  have hclean' : clean b := by
    intro i
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,
      if_pos ((privatePorts_mem s _).mpr i.isLt)]
  have hkeep (i : Fin (s+3)) (hi : s ≤ i.val) : b.stacks i = u.stacks i := by
    rw [hbs,ProducerFieldLoader.clearManyStacks_apply,if_neg]
    exact fun h => (Nat.not_lt.mpr hi) ((privatePorts_mem s i).mp h)
  have hzlen (i : Fin s) : (z.stacks i).length ≤ input.length+t+1 := by
    have h := RetrievalCandidateTraversal.trace_stack_growth
      (compiled kernel inputPort outputPort) (compiled_halt_trace hz inputPort outputPort) i
    change (z.stacks i).length ≤ (localState.stacks i).length+(t+1) at h
    by_cases hi : i = inputPort
    · subst i
      rw [show localState.stacks inputPort = input from hcInput] at h
      omega
    · rw [hlocal i hi] at h
      simp at h
      omega
  have hvlen (i : Fin s) : (u.stacks (localStacks s i)).length ≤ input.length+T+1 := by
    by_cases hi : i = outputPort
    · subst i; rw [huOut]; simp
    · rw [huf _ (fun h => hi (localStacks_inj s h)) (hpay i),
        embedState_stack (localRegs r) (localStacks s) c z (localStacks_inj s) i]
      exact (hzlen i).trans (by omega)
  have hbound := ProducerWorkspaceReset.clearCost_le (privatePorts s) u (input.length+T+1) (by
    intro i hi
    have h := hvlen ⟨i.val,(privatePorts_mem s i).mp hi⟩
    exact h)
  have hplen : (privatePorts s).length = s := by simp [privatePorts]
  rw [hplen] at hbound
  refine ⟨_,b,hc.seq (he.seq (hu.seq hb)),?_,hclean',
    (hkeep (payload s) (by change s ≤ s+1; omega)).trans huPay,?_,?_⟩
  · unfold allowance
    simp only [List.length_reverse]
    omega
  · intro i hi hne
    exact (hkeep i hi).trans ((huf i (local_ne_external outputPort i hi).symm hne).trans
      ((hfstack i hi).trans (hcf i hne (local_ne_external inputPort i hi).symm)))
  · intro j hj
    have h1 : j ≠ value r := by
      intro he; subst j; change r+3 ≤ r at hj; omega
    have h2 : j ≠ present r := by
      intro he; subst j; change r+3 ≤ r+1 at hj; omega
    exact (hbr j h1 h2).trans ((hur j h1 h2).trans
      ((hfreg j (by omega)).trans (hcr j h1 h2)))

#print axioms command_eval
end GIR.Complexity.PacketProducer
