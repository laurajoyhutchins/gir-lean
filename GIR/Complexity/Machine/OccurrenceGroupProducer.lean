import GIR.Complexity.Machine.OccurrenceProducer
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

def state (rs : Fin 8 → Bool) (source payload query copy tmp index acc scratch : List Bool) :
    Data := ⟨rs, fun j =>
    if j = 0 then source else if j = 1 then payload else if j = 2 then query else
    if j = 3 then copy else if j = 4 then tmp else if j = 5 then index else
    if j = 6 then acc else scratch⟩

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

set_option maxHeartbeats 2000000 in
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
    have h := ParserProgram.frame_trace word tail [] (rs 0) (rs 1)
    rw [List.append_nil] at h
    exact h
  let e := embedState parserRegs parserStacks a bl
  let rf := e.regs
  have h := eval_call_from_state ParserProgram.frameProgram parserRegs parserStacks a
    parserRegs.injective parserStacks.injective ht
  have he : e = state rf tail word.reverse query [] [] index acc [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact embedState_stack parserRegs parserStacks a bl parserStacks.injective 0
      · exact embedState_stack parserRegs parserStacks a bl parserStacks.injective 1
      all_goals
        apply embedState_stack_frame parserRegs parserStacks a bl
        rintro ⟨j,hj⟩
        fin_cases j <;> contradiction
  change Eval readField _ a e at h
  rw [he] at h
  exact ⟨rf,h⟩

set_option maxHeartbeats 2000000 in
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
      · exact (embedState_stack cmpRegs cmpStacks a b cmpStacks.injective 0).trans hsource
      · exact (embedState_stack cmpRegs cmpStacks a b cmpStacks.injective 1).trans hpayload
      · exact (embedState_stack cmpRegs cmpStacks a b cmpStacks.injective 2).trans hquery
      · exact (embedState_stack cmpRegs cmpStacks a b cmpStacks.injective 3).trans hcopy
      · exact (embedState_stack cmpRegs cmpStacks a b cmpStacks.injective 4).trans htmp
      all_goals
        apply embedState_stack_frame cmpRegs cmpStacks a b
        rintro ⟨j,hj⟩
        fin_cases j <;> contradiction
  have hcall := eval_call_from_state (compiled ExecCNFMembership.callback 0 1)
    cmpRegs cmpStacks a cmpRegs.injective cmpStacks.injective htrace
  change Eval compare _ a e at hcall
  rw [he] at hcall
  refine ⟨t+1,rf,?_,hcall,?_⟩
  · exact Nat.add_le_add_right ht 1
  · exact (embedState_register cmpRegs cmpStacks a b cmpRegs.injective 4).trans hans

set_option maxHeartbeats 2000000 in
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
      · apply embedState_stack_frame emitRegs emitStacks b bl; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame emitRegs emitStacks b bl; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame emitRegs emitStacks b bl; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · apply embedState_stack_frame emitRegs emitStacks b bl; rintro ⟨j,hj⟩; fin_cases j <;> contradiction
      · exact embedState_stack emitRegs emitStacks b bl emitStacks.injective 3
      · exact embedState_stack emitRegs emitStacks b bl emitStacks.injective 1
      · exact embedState_stack emitRegs emitStacks b bl emitStacks.injective 2
      · exact embedState_stack emitRegs emitStacks b bl emitStacks.injective 0
  have hcall := eval_call_from_state (compiled OccurrenceProducer.emitWord 0 2)
    emitRegs emitStacks b emitRegs.injective emitStacks.injective ht
  change Eval (.call (ProgramLinking.liftProgram (compiled OccurrenceProducer.emitWord 0 2) emitRegs emitStacks)) _ b e at hcall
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

set_option maxHeartbeats 2000000 in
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
    refine ⟨6*word.length+4+(t+((7*index.length+5+(3*index.length+3+(5*index.length+7)+1)+1)+3)),Function.update r3 0 true,?_,?_⟩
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
    refine ⟨6*word.length+4+(t+(1+3)),Function.update r2 0 true,?_,?_⟩
    · unfold visitCost; simp only [List.length_reverse] at *; omega
    · simpa only [visit,hmatch,if_neg,ite_false] using hr.seq (hc.seq (hcond.seq ha))

#print axioms visit_eval

private def popTag : Code := atom (.pop 0 5 6)
def scanLoop : Code := .while 5 (.seq visit popTag)
def scan : Code := .seq popTag scanLoop

private theorem popTag_eval (rs : Fin 8 → Bool) (tag : Bool)
    (source query index acc : List Bool) :
    Eval popTag 1
      (state rs (tag::source) [] query [] [] index acc [])
      (state (readRegs rs 5 6 (some tag)) source [] query [] [] index acc []) := by
  apply Eval.base
  have h := StructuredProgram.Eval.atom (.pop (0 : Fin 8) (5 : Fin 8) 6)
    (state rs (tag::source) [] query [] [] index acc [])
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · funext j; fin_cases j <;> rfl

private def cursor (words : List (List Bool)) (suffix : List Bool) : List Bool :=
  match words with
  | [] => suffix
  | w::ws => Encoding.frame w++Encoding.encodeList id ws++suffix

/-- Selected occurrence records in forward index order. This is the
specification of the actual scan, not an input to its command. -/
def groupWords (query : List Bool) : List (List Bool) → Nat → List (List Bool)
  | [],_ => []
  | w::ws,i =>
    if w = query then Encoding.encodeNat (2*i)::groupWords query ws (i+1)
    else groupWords query ws (i+1)

def scanCost (query : List Bool) : List (List Bool) → Nat → Nat
  | [],_ => 2
  | w::ws,i => visitCost w query i+scanCost query ws (i+1)+2

private theorem scanLoop_eval (words : List (List Bool)) (query suffix : List Bool)
    (i : Nat) (rs : Fin 8 → Bool) (htag : rs 5 = !words.isEmpty)
    (acc : List (List Bool)) :
    ∃ t rf, t+1 ≤ scanCost query words i ∧
      Eval scanLoop t
        (state rs (cursor words suffix) [] query.reverse [] []
          (Encoding.encodeNat (2*i)) (Encoding.encodeList id acc) [])
        (state rf suffix [] query.reverse [] [] (Encoding.encodeNat (2*(i+words.length)))
          (Encoding.encodeList id ((groupWords query words i).reverse++acc)) []) := by
  induction words generalizing i rs acc with
  | nil =>
    have hf : rs 5 = false := htag
    exact ⟨1,rs,by simp [scanCost],Eval.while_false hf⟩
  | cons w ws ih =>
    let tail := Encoding.encodeList id ws++suffix
    let acc' := if w = query then Encoding.encodeNat (2*i)::acc else acc
    have hacc : (if w = query then true::(Encoding.frame (Encoding.encodeNat (2*i))++
        Encoding.encodeList id acc) else Encoding.encodeList id acc) =
        Encoding.encodeList id acc' := by
      by_cases h : w = query <;> simp [acc',h,Encoding.encodeList]
    obtain ⟨t,r1,ht,hv⟩ := visit_eval rs w query tail (Encoding.encodeList id acc) i
    rw [hacc] at hv
    let r2 := readRegs r1 5 6 (some (!ws.isEmpty))
    have hr2 : r2 5 = !ws.isEmpty := by simp [r2,readRegs]
    have hp : Eval popTag 1
        (state r1 tail [] query.reverse [] [] (Encoding.encodeNat (2*(i+1)))
          (Encoding.encodeList id acc') [])
        (state r2 (cursor ws suffix) [] query.reverse [] []
          (Encoding.encodeNat (2*(i+1))) (Encoding.encodeList id acc') []) := by
      cases ws with
      | nil => exact popTag_eval r1 false suffix _ _ _
      | cons a as =>
        simpa only [tail,cursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
          List.cons_append,List.append_assoc,r2,id_eq] using
          popTag_eval r1 true (Encoding.frame a++Encoding.encodeList id as++suffix) _ _ _
    obtain ⟨u,rf,hu,hl⟩ := ih (i+1) r2 hr2 acc'
    have htag' : rs 5 = true := htag
    have he := Eval.while_true (test := (5 : Fin 8)) htag' (hv.seq hp) hl
    refine ⟨t+1+u+1,rf,?_,?_⟩
    · simp only [scanCost] at *; omega
    · have hi : i+1+ws.length = i+(w::ws).length := by simp; omega
      rw [hi] at he
      by_cases h : w = query
      · simpa only [scanLoop,cursor,tail,groupWords,h,if_pos,ite_true,List.reverse_cons,
          List.append_assoc,List.singleton_append,acc'] using he
      · simpa only [scanLoop,cursor,tail,groupWords,h,if_neg,ite_false,acc',List.append_assoc] using he

/-- Full group scan consumes a copy of the original-ID list, preserving
the runtime query and producing exactly the selected occurrence records.
All indices are visited, including when the group is empty or singleton. -/
theorem scan_eval (words : List (List Bool)) (query suffix : List Bool)
    (i : Nat) (rs : Fin 8 → Bool) (acc : List (List Bool)) :
    ∃ t rf, t ≤ scanCost query words i ∧
      Eval scan t
        (state rs (Encoding.encodeList id words++suffix) [] query.reverse [] []
          (Encoding.encodeNat (2*i)) (Encoding.encodeList id acc) [])
        (state rf suffix [] query.reverse [] [] (Encoding.encodeNat (2*(i+words.length)))
          (Encoding.encodeList id ((groupWords query words i).reverse++acc)) []) := by
  let r := readRegs rs 5 6 (some (!words.isEmpty))
  have hr : r 5 = !words.isEmpty := by simp [r,readRegs]
  have hp : Eval popTag 1
      (state rs (Encoding.encodeList id words++suffix) [] query.reverse [] []
        (Encoding.encodeNat (2*i)) (Encoding.encodeList id acc) [])
      (state r (cursor words suffix) [] query.reverse [] []
        (Encoding.encodeNat (2*i)) (Encoding.encodeList id acc) []) := by
    cases words with
    | nil => exact popTag_eval rs false suffix _ _ _
    | cons w ws =>
      simpa only [cursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
        List.cons_append,List.append_assoc,r,id_eq] using
        popTag_eval rs true (Encoding.frame w++Encoding.encodeList id ws++suffix) _ _ _
  obtain ⟨t,rf,ht,he⟩ := scanLoop_eval words query suffix i r hr acc
  exact ⟨1+t,rf,by omega,hp.seq he⟩

#print axioms scan_eval


/-- A full measured group scan is bounded by one product of the common
word/index bound and the number of occurrence records. -/
theorem scanCost_polynomial (query : List Bool) (words : List (List Bool))
    (i B : Nat) (hq : query.length ≤ B+1)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (hi : i+words.length ≤ B) :
    scanCost query words i ≤ 150*(B+1)*words.length+2 := by
  induction words generalizing i with
  | nil => simp [scanCost]
  | cons w ws ih =>
    have hl := hw w (by simp)
    have ht := ih (i+1) (fun a ha => hw a (by simp [ha]))
      (by simp only [List.length_cons] at hi; omega)
    have hvisit : visitCost w query i+2 ≤ 150*(B+1) := by
      unfold visitCost
      simp only [List.length_cons] at hi
      omega
    rw [scanCost,List.length_cons,Nat.mul_succ]
    omega

#print axioms scanCost_polynomial

/-- The polynomial envelope bounds the very same execution witness. -/
theorem scan_polynomial (words : List (List Bool)) (query suffix : List Bool)
    (i : Nat) (rs : Fin 8 → Bool) (acc : List (List Bool)) (B : Nat) (hq : query.length ≤ B+1)
    (hw : ∀ w ∈ words, w.length ≤ B+1) (hi : i+words.length ≤ B)
    :
    ∃ t rf, t ≤ 150*(B+1)*words.length+2 ∧
      Eval scan t
        (state rs (Encoding.encodeList id words++suffix) [] query.reverse [] []
          (Encoding.encodeNat (2*i)) (Encoding.encodeList id acc) [])
        (state rf suffix [] query.reverse [] [] (Encoding.encodeNat (2*(i+words.length)))
          (Encoding.encodeList id ((groupWords query words i).reverse++acc)) []) := by
  obtain ⟨t,rf,ht,he⟩ := scan_eval words query suffix i rs acc
  exact ⟨t,rf,ht.trans (scanCost_polynomial query words i B hq hw hi),he⟩

#print axioms scan_polynomial

end GIR.Complexity.OccurrenceGroupProducer
