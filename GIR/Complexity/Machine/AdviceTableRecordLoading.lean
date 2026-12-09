import GIR.Complexity.Machine.RetrievalCursorReload
import GIR.Complexity.Machine.ProducerFieldLoader
import GIR.Complexity.Machine.AdviceContributionMachine
import GIR.Complexity.Machine.IndexedRecordTraversal

/-! Visit every supplied low-order advice record, preserving the query
archive and both signed buckets. The iterator uses a consumable remaining
coefficient mass invariant. -/
namespace GIR.Complexity.AdviceTableTraversal
open GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
set_option maxHeartbeats 200000

def payload (e : Mask × Int) : List Bool :=
  encodeRecords [e.1,binaryNat e.2.natAbs,[decide (e.2 < 0)]]
def records (ks : List Mask) (vs : List Int) : List (List Bool) :=
  (ks.zip vs).map payload
abbrev Data := StructuredProgram.State 21 13
abbrev Code := Cmd 21 13

def coreRegs : Fin 15 → Fin 21 := Fin.castAdd 6
def coreStacks : Fin 6 → Fin 13 := Fin.castAdd 7

def outer : RecordPrograms.Ports 21 13 where
  tag := 18
  present := 19
  found := 20
  source := 7
  payload := 8
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def field : RecordPrograms.Ports 21 13 where
  tag := 15
  present := 16
  found := 17
  source := 9
  payload := 10
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def workPorts : List (Fin 13) := [2,3,4,5,9,10,11]
def reset : Code := ProducerFieldLoader.clearMany 15 16 workPorts
def restore : Code := RetrievalCursorReload.reload 6 5 12 15 16
def unpack : Code :=
  .seq (.call (StackRoutines.transferProgram 8 9 15 16))
  (.seq (ProducerFieldLoader.readField field 4)
  (.seq (ProducerFieldLoader.readField field 2)
  (.seq (ProducerFieldLoader.readField field 11)
  (.seq (RecordPrograms.atom (.pop 9 15 16))
        (RecordPrograms.atom (.pop 11 14 16))))))
def addEntry : Code :=
  liftCommand AdviceContributionMachine.command 4 0 coreRegs coreStacks
def callback : Code := .seq reset (.seq restore (.seq unpack addEntry))
def command : Code := RecordPrograms.iterate outer callback

theorem protected_workPorts :
    ∀ i ∈ workPorts, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 12 := by decide

/-- The archive, buckets and the two outer record ports are the only
persistent stacks. All scratch is empty at each callback boundary. -/
def work (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail packet mag key query cursor sign : List Bool) : Data :=
  ⟨r, fun i => match i.val with
    | 0 => binaryNat a.positive
    | 1 => binaryNat a.negative
    | 2 => mag
    | 4 => key
    | 5 => query
    | 6 => s
    | 7 => tail
    | 8 => packet
    | 9 => cursor
    | 11 => sign
    | _ => []⟩

def clean (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail packet : List Bool) : Data :=
  work r a s tail packet [] [] [] [] []

def control (r q : Fin 21 → Bool) : Prop := ∀ i : Fin 21, 18 ≤ i.val → q i = r i

theorem control_refl (r : Fin 21 → Bool) : control r r := fun _ _ => rfl
theorem control_trans {r q p : Fin 21 → Bool} (h : control r q) (h' : control q p) : control r p :=
  fun i hi => (h' i hi).trans (h i hi)

theorem reset_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail packet : List Bool) :
    ∃ q n, Eval reset n (clean r a s tail packet) (clean q a s tail packet) ∧ n ≤ 21 ∧ control r q := by
  let d := clean r a s tail packet
  obtain ⟨n,b,hb,hn,hs,hr⟩ := ProducerFieldLoader.clearMany_eval 15 16 workPorts d
  have hstate : b = clean b.regs a s tail packet := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · change b.stacks = d.stacks
      rw [hs]
      funext i
      rw [ProducerFieldLoader.clearManyStacks_apply]
      fin_cases i <;> rfl
  have hcost : (workPorts.map (fun i => 2*(d.stacks i).length+3)).sum = 21 := rfl
  rw [hcost] at hn
  refine ⟨b.regs,n,hstate ▸ hb,hn,?_⟩
  intro i hi
  exact hr i (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

theorem restore_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail packet : List Bool) :
    ∃ q, Eval restore (7*s.length+8) (clean r a s tail packet)
      (work q a s tail packet [] [] s [] []) ∧ control r q := by
  let d := clean r a s tail packet
  obtain ⟨b,hb,hs,hr⟩ := RetrievalCursorReload.reload_eval 6 5 12 15 16
    (by decide) (by decide) (by decide) (by decide) d (by rfl)
  have hstate : b = work b.regs a s tail packet [] [] s [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · rw [hs]
      funext i
      fin_cases i <;> rfl
  have hcost : 2*(d.stacks 5).length+7*(d.stacks 6).length+8 = 7*s.length+8 := by
    change 2*0+7*s.length+8 = _
    omega
  rw [hcost] at hb
  refine ⟨b.regs,hstate ▸ hb,?_⟩
  intro i hi
  rw [hr]
  exact StackRoutines.readRegs_frame _ _ _ _ _ (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

/-- Transfer the physical outer payload back to forward order. -/
theorem transfer_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail bits : List Bool) :
    ∃ q, Eval (.call (StackRoutines.transferProgram 8 9 15 16)) (3*bits.length+3)
      (work r a s tail bits.reverse [] [] s [] [])
      (work q a s tail [] [] [] s bits []) ∧ control r q := by
  let d := work r a s tail bits.reverse [] [] s [] []
  let b : Data := ⟨readRegs d.regs 15 16 none,StackRoutines.transferStacks 8 9 d.stacks⟩
  have h := ListRegisterProgram.transfer_run 8 9 15 16 (by decide) (by decide) d.regs d.stacks
  have hlen : (d.stacks 8).length = bits.length := List.length_reverse
  rw [hlen] at h
  have he : Eval (.call (StackRoutines.transferProgram 8 9 15 16)) (3*bits.length+3) d b := .call _ h
  have hstate : b = work b.regs a s tail [] [] [] s bits [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i <;> first | rfl | simp [b,StackRoutines.transferStacks,d,work]
  refine ⟨b.regs,hstate ▸ he,?_⟩
  intro i hi
  exact StackRoutines.readRegs_frame _ _ _ _ _ (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

/-- Pop the list terminator and the single sign bit. -/
theorem sign_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask) (tail u m : List Bool) (neg : Bool) :
    ∃ q, Eval (.seq (RecordPrograms.atom (.pop 9 15 16)) (RecordPrograms.atom (.pop 11 14 16))) 2
      (work r a s tail [] m u s [false] [neg])
      (work q a s tail [] m u s [] []) ∧ q 14 = neg ∧ control r q := by
  let d := work r a s tail [] m u s [false] [neg]
  let b := (StructuredProgram.Atom.pop (9 : Fin 13) (15 : Fin 21) 16).eval d
  let c := (StructuredProgram.Atom.pop (11 : Fin 13) (14 : Fin 21) 16).eval b
  have hc : c = work c.regs a s tail [] m u s [] [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  refine ⟨c.regs,hc ▸ ((Eval.base (StructuredProgram.Eval.atom _ d)).seq (Eval.base (StructuredProgram.Eval.atom _ b))),rfl,?_⟩
  intro i hi
  have h14 : i ≠ 14 := by intro h; subst i; contradiction
  have h15 : i ≠ 15 := by intro h; subst i; contradiction
  have h16 : i ≠ 16 := by intro h; subst i; contradiction
  simp [c,b,d,work,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,StructuredProgram.State.ofCfg,execInstr,readRegs,h14,h15,h16]

theorem load_key_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail bits rest : List Bool) :
    ∃ q, Eval (ProducerFieldLoader.readField field 4) (9*bits.length+8)
      (work r a s tail [] [] [] s (true::(Encoding.frame bits++rest)) [])
      (work q a s tail [] [] bits s rest []) ∧ control r q := by
  let d := work r a s tail [] [] [] s (true::(Encoding.frame bits++rest)) []
  obtain ⟨b,hb,hs,hp,hd,hf,hr⟩ := ProducerFieldLoader.readField_eval_frame
    field 4 (by decide) (by decide) d bits rest (by rfl) (by rfl) (by rfl)
  have hstate : b = work b.regs a s tail [] [] bits s rest [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact hf 0 (by decide) (by decide) (by decide)
      · exact hf 1 (by decide) (by decide) (by decide)
      · exact hf 2 (by decide) (by decide) (by decide)
      · exact hf 3 (by decide) (by decide) (by decide)
      · exact hd
      · exact hf 5 (by decide) (by decide) (by decide)
      · exact hf 6 (by decide) (by decide) (by decide)
      · exact hf 7 (by decide) (by decide) (by decide)
      · exact hf 8 (by decide) (by decide) (by decide)
      · exact hs
      · exact hp
      · exact hf 11 (by decide) (by decide) (by decide)
      · exact hf 12 (by decide) (by decide) (by decide)
  refine ⟨b.regs,hstate ▸ hb,?_⟩
  intro i hi
  exact hr i (by intro h; subst i; contradiction) (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

theorem load_magnitude_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail bits rest : List Bool) (u : List Bool) :
    ∃ q, Eval (ProducerFieldLoader.readField field 2) (9*bits.length+8)
      (work r a s tail [] [] u s (true::(Encoding.frame bits++rest)) [])
      (work q a s tail [] bits u s rest []) ∧ control r q := by
  let d := work r a s tail [] [] u s (true::(Encoding.frame bits++rest)) []
  obtain ⟨b,hb,hs,hp,hd,hf,hr⟩ := ProducerFieldLoader.readField_eval_frame
    field 2 (by decide) (by decide) d bits rest (by rfl) (by rfl) (by rfl)
  have hstate : b = work b.regs a s tail [] bits u s rest [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact hf 0 (by decide) (by decide) (by decide)
      · exact hf 1 (by decide) (by decide) (by decide)
      · exact hd
      · exact hf 3 (by decide) (by decide) (by decide)
      · exact hf 4 (by decide) (by decide) (by decide)
      · exact hf 5 (by decide) (by decide) (by decide)
      · exact hf 6 (by decide) (by decide) (by decide)
      · exact hf 7 (by decide) (by decide) (by decide)
      · exact hf 8 (by decide) (by decide) (by decide)
      · exact hs
      · exact hp
      · exact hf 11 (by decide) (by decide) (by decide)
      · exact hf 12 (by decide) (by decide) (by decide)
  refine ⟨b.regs,hstate ▸ hb,?_⟩
  intro i hi
  exact hr i (by intro h; subst i; contradiction) (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

theorem load_sign_eval (r : Fin 21 → Bool) (a : SignedTotals) (s : Mask)
    (tail bits rest : List Bool) (u m : List Bool) :
    ∃ q, Eval (ProducerFieldLoader.readField field 11) (9*bits.length+8)
      (work r a s tail [] m u s (true::(Encoding.frame bits++rest)) [])
      (work q a s tail [] m u s rest bits) ∧ control r q := by
  let d := work r a s tail [] m u s (true::(Encoding.frame bits++rest)) []
  obtain ⟨b,hb,hs,hp,hd,hf,hr⟩ := ProducerFieldLoader.readField_eval_frame
    field 11 (by decide) (by decide) d bits rest (by rfl) (by rfl) (by rfl)
  have hstate : b = work b.regs a s tail [] m u s rest bits := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i
      fin_cases i
      · exact hf 0 (by decide) (by decide) (by decide)
      · exact hf 1 (by decide) (by decide) (by decide)
      · exact hf 2 (by decide) (by decide) (by decide)
      · exact hf 3 (by decide) (by decide) (by decide)
      · exact hf 4 (by decide) (by decide) (by decide)
      · exact hf 5 (by decide) (by decide) (by decide)
      · exact hf 6 (by decide) (by decide) (by decide)
      · exact hf 7 (by decide) (by decide) (by decide)
      · exact hf 8 (by decide) (by decide) (by decide)
      · exact hs
      · exact hp
      · exact hd
      · exact hf 12 (by decide) (by decide) (by decide)
  refine ⟨b.regs,hstate ▸ hb,?_⟩
  intro i hi
  exact hr i (by intro h; subst i; contradiction) (by intro h; subst i; contradiction) (by intro h; subst i; contradiction)

#print axioms reset_eval
#print axioms restore_eval
#print axioms transfer_eval
#print axioms sign_eval
#print axioms load_key_eval
#print axioms load_magnitude_eval
#print axioms load_sign_eval
end GIR.Complexity.AdviceTableTraversal
