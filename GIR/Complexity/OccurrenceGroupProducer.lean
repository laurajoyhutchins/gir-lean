import GIR.Complexity.OccurrenceProducer
import OAI.Algorithms.SubexponentialSAT.ExecCNFMembership

/-! Group production consumes the actual original-ID record list, using
the recovered preserving membership comparison. The scan never stops
early on a match. The positional counter is independent of matches. -/
namespace GIR.Complexity.OccurrenceGroupProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState)

abbrev Data := StructuredProgram.State 8 8
abbrev Code := Cmd 8 8

private def state (rs : Fin 8 → Bool) (source payload query copy tmp index acc scratch : List Bool) :
    Data := ⟨rs, ![source,payload,query,copy,tmp,index,acc,scratch]⟩

private def cmpRegs : Fin 7 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def cmpStacks : Fin 5 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def parserRegs : Fin 2 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def parserStacks : Fin 2 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def emitRegs : Fin 3 ↪ Fin 8 := Fin.castLEEmb (by decide)
private def emitStacks : Fin 4 ↪ Fin 8 where
  toFun := ![7,5,6,4]
  inj' := by decide

def compare : Code := .call (ProgramLinking.liftProgram
  (compiled ExecCNFMembership.callback 0 1) cmpRegs cmpStacks)
def readField : Code := .call (ProgramLinking.liftProgram ParserProgram.frameProgram
  parserRegs parserStacks)
def emitIndex : Code := .seq (.call (copyProgram 5 7 4 0 1))
  (.call (ProgramLinking.liftProgram (compiled OccurrenceProducer.emitWord 0 2)
    emitRegs emitStacks))

private def atom (a : StructuredProgram.Atom 8 8) : Code := .base (.atom a)

def advanceIndex : Code := .seq (atom (.set 0 true))
  (.seq (atom (.push 5 0)) (atom (.push 5 0)))

def visit : Code := .seq readField (.seq compare
  (.seq (.ite 4 emitIndex (.base .skip)) advanceIndex))

private theorem readField_eval (rs : Fin 8 → Bool)
    (word tail query index acc : List Bool) :
    ∃ rf, Eval readField (6*word.length+4)
      (state rs (Encoding.frame word++tail) [] query [] [] index acc [])
      (state rf tail word.reverse query [] [] index acc []) := by
  let a := state rs (Encoding.frame word++tail) [] query [] [] index acc []
  let al : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair (rs 0) (rs 1),ParserProgram.pair (Encoding.frame word++tail) []⟩
  let bl : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true,ParserProgram.pair tail word.reverse⟩
  have ha : projectState parserRegs parserStacks a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have ht : Trace ParserProgram.frameProgram (6*word.length+4)
      ((projectState parserRegs parserStacks a).withPC (some ParserProgram.frameProgram.entry))
      (bl.withPC none) := by
    rw [ha]
    simpa only [List.append_nil] using ParserProgram.frame_trace word tail [] (rs 0) (rs 1)
  let e := embedState parserRegs parserStacks a bl
  let rf := e.regs
  have h := eval_call_from_state ParserProgram.frameProgram parserRegs parserStacks a
    parserRegs.injective parserStacks.injective ht
  have he : e = state rf tail word.reverse query [] [] index acc [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact embedState_stack _ _ _ _ parserStacks.injective 0
      · exact embedState_stack _ _ _ _ parserStacks.injective 1
      all_goals
        apply embedState_stack_frame
        rintro ⟨j,hj⟩
        fin_cases j <;> contradiction
  rw [he] at h
  exact ⟨rf,h⟩

private theorem compare_eval (rs : Fin 8 → Bool)
    (source payload query index acc : List Bool) :
    ∃ t rf, t ≤ 20*(payload.length+query.length+1)+1 ∧
      Eval compare t (state rs source payload query [] [] index acc [])
        (state rf source [] query [] [] index acc []) ∧
      rf 4 = decide (payload = query) := by
  let a := state rs source payload query [] [] index acc []
  let al := projectState cmpRegs cmpStacks a
  obtain ⟨t,ht,b,h,hans,hsource,hpayload,hquery,hcopy,htmp,_,_⟩ :=
    ExecCNFMembership.callback_eval al (by rfl) (by rfl)
  have htrace := compiled_halt_trace h 0 1
  let e := embedState cmpRegs cmpStacks a b
  let rf := e.regs
  have he : e = state rf source [] query [] [] index acc [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact (embedState_stack _ _ _ _ cmpStacks.injective 0).trans hsource
      · exact (embedState_stack _ _ _ _ cmpStacks.injective 1).trans hpayload
      · exact (embedState_stack _ _ _ _ cmpStacks.injective 2).trans hquery
      · exact (embedState_stack _ _ _ _ cmpStacks.injective 3).trans hcopy
      · exact (embedState_stack _ _ _ _ cmpStacks.injective 4).trans htmp
      all_goals
        apply embedState_stack_frame
        rintro ⟨j,hj⟩
        fin_cases j <;> contradiction
  have hcall := eval_call_from_state (compiled ExecCNFMembership.callback 0 1)
    cmpRegs cmpStacks a cmpRegs.injective cmpStacks.injective htrace
  rw [he] at hcall
  refine ⟨t+1,rf,?_,hcall,?_⟩
  · exact Nat.add_le_add_right ht 1
  · exact (embedState_register _ _ _ _ cmpRegs.injective 4).trans hans

private theorem emitIndex_eval (rs : Fin 8 → Bool)
    (source query index acc : List Bool) :
    ∃ rf, Eval emitIndex (7*index.length+5+(3*index.length+3+(5*index.length+7)+1))
      (state rs source [] query [] [] index acc [])
      (state rf source [] query [] [] index (true::(Encoding.frame index++acc)) []) := by
  let a := state rs source [] query [] [] index acc []
  let br := readRegs rs 0 1 none
  let b := state br source [] query [] [] index acc index
  have hb : (⟨readRegs a.regs 0 1 none,copyStacks 5 7 a.stacks⟩ : Data) = b := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> simp [a,b,state,copyStacks]
  have hc : Eval (.call (copyProgram 5 7 4 0 1)) (7*index.length+5) a
      ⟨readRegs a.regs 0 1 none,copyStacks 5 7 a.stacks⟩ :=
    Eval.call _ (ListRegisterProgram.copy_run 5 7 4 0 1
      (by decide) (by decide) (by decide) (by decide) a.regs a.stacks (by rfl))
  rw [hb] at hc
  let al := filterState (br 0) (br 1) (br 2) index index acc []
  let bl := filterState true false (br 2) [] index (true::(Encoding.frame index++acc)) []
  have ha : projectState emitRegs emitStacks b = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have ht := compiled_halt_trace
    (OccurrenceProducer.emitWord_eval index index acc (br 0) (br 1) (br 2)) 0 2
  change Trace (compiled OccurrenceProducer.emitWord 0 2) _
    (al.withPC (some (compiled OccurrenceProducer.emitWord 0 2).entry))
    (bl.withPC none) at ht
  rw [← ha] at ht
  let e := embedState emitRegs emitStacks b bl
  let rf := e.regs
  have he : e = state rf source [] query [] [] index (true::(Encoding.frame index++acc)) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · apply embedState_stack_frame; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · exact embedState_stack _ _ _ _ emitStacks.injective 3
      · exact embedState_stack _ _ _ _ emitStacks.injective 1
      · exact embedState_stack _ _ _ _ emitStacks.injective 2
      · exact embedState_stack _ _ _ _ emitStacks.injective 0
  have hcall := eval_call_from_state (compiled OccurrenceProducer.emitWord 0 2)
    emitRegs emitStacks b emitRegs.injective emitStacks.injective ht
  rw [he] at hcall
  exact ⟨rf,hc.seq hcall⟩

private theorem advanceIndex_eval (rs : Fin 8 → Bool)
    (source query index acc : List Bool) :
    Eval advanceIndex 3
      (state rs source [] query [] [] index acc [])
      (state (Function.update rs 0 true) source [] query [] [] (true::true::index) acc []) := by
  let r := Function.update rs 0 true
  have hs : Eval (atom (.set 0 true)) 1
      (state rs source [] query [] [] index acc [])
      (state r source [] query [] [] index acc []) := by
    exact Eval.base (StructuredProgram.Eval.atom (.set 0 true) _)
  have hp (w : List Bool) : Eval (atom (.push 5 0)) 1
      (state r source [] query [] [] w acc [])
      (state r source [] query [] [] (true::w) acc []) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push (5 : Fin 8) (0 : Fin 8))
      (state r source [] query [] [] w acc [])
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  exact hs.seq ((hp index).seq (hp (true::index)))

def visitCost (word query : List Bool) (i : Nat) : Nat :=
  6*word.length+4+(20*(word.length+query.length+1)+1)+
    (15*(2*i+1)+17)+3

/-- One actual original-ID visit emits the current occurrence exactly when
the original variable matches the runtime query. The counter advances
even on a mismatch. Both source suffix and query are preserved. -/
theorem visit_eval (rs : Fin 8 → Bool) (word query tail acc : List Bool) (i : Nat) :
    ∃ t rf, t ≤ visitCost word query i ∧
      Eval visit t
        (state rs (Encoding.frame word++tail) [] query.reverse [] []
          (Encoding.encodeNat (2*i)) acc [])
        (state rf tail [] query.reverse [] [] (Encoding.encodeNat (2*(i+1)))
          (if word = query then true::(Encoding.frame (Encoding.encodeNat (2*i))++acc)
            else acc) []) := by
  let index := Encoding.encodeNat (2*i)
  obtain ⟨r1,hr⟩ := readField_eval rs word tail query.reverse index acc
  obtain ⟨t,r2,ht,hc,hanswer⟩ := compare_eval r1 tail word.reverse query.reverse index acc
  have hlen : index.length = 2*i+1 := Encoding.length_encodeNat _
  have hi : true::true::index = Encoding.encodeNat (2*(i+1)) := by
    rw [show 2*(i+1)=2+2*i by omega]
    simp only [index,Encoding.encodeNat,List.replicate_add,List.append_assoc] <;> rfl
  by_cases hmatch : word = query
  · have htrue : r2 4 = true := by simp [hanswer,hmatch]
    obtain ⟨r3,he⟩ := emitIndex_eval r2 tail query.reverse index acc
    have hcond := Eval.ite_true (test := (4 : Fin 8)) (no := .base .skip) htrue he
    have ha := advanceIndex_eval r3 tail query.reverse index (true::(Encoding.frame index++acc))
    rw [hi] at ha
    refine ⟨_,_,?_,?_⟩
    · unfold visitCost; simp only [List.length_reverse,hlen] at *; omega
    · simpa only [visit,hmatch,if_pos] using hr.seq (hc.seq (hcond.seq ha))
  · have hfalse : r2 4 = false := by
      simpa [hmatch] using hanswer
    have hcond : Eval (.ite 4 emitIndex (.base .skip)) 1
        (state r2 tail [] query.reverse [] [] index acc [])
        (state r2 tail [] query.reverse [] [] index acc []) :=
      Eval.ite_false hfalse (Eval.base (.skip _))
    have ha := advanceIndex_eval r2 tail query.reverse index acc
    rw [hi] at ha
    refine ⟨_,_,?_,?_⟩
    · unfold visitCost; simp only [List.length_reverse] at *; omega
    · simpa only [visit,hmatch,if_neg] using hr.seq (hc.seq (hcond.seq ha))

#print axioms visit_eval
end GIR.Complexity.OccurrenceGroupProducer
