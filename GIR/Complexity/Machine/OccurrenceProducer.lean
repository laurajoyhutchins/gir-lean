import OAI.Algorithms.SubexponentialSAT.SubexpNormalizeProgram
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.ParserProgram
import OAI.Algorithms.SubexponentialSAT.ProgramStateFrames
import OAI.Algorithms.SubexponentialSAT.CounterPrograms
import OAI.Algorithms.SubexponentialSAT.Encoding

/-! The first raw-occurrence producer boundary: decode the literal word
already used by the normalized DFS body. Adapt the existing unary pair
scan to emit one variable-ID mark per pair, retaining polarity as a
Boolean register. No conversion through an unbounded host integer. -/
namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms

/-- Input is an ordinary unary literal field, followed by an arbitrary
suffix. Output is a unary variable field prepended to the output suffix.
Register 2 returns the sign. All 12 labels are fixed. -/
abbrev literalProgram : Program 3 2 12 where
  inputStack := 0
  outputStack := 1
  entry := 0
  code q := match q.val with
    | 0 => .set 0 false 1
    | 1 => .push 1 0 2
    | 2 => .pop 0 0 1 3
    | 3 => .branch 1 4 9
    | 4 => .branch 0 5 9
    | 5 => .pop 0 0 1 6
    | 6 => .branch 1 7 9
    | 7 => .branch 0 8 10
    | 8 => .push 1 0 2
    | 9 => .set 2 false 11
    | 10 => .set 2 true 11
    | _ => .halt

private def cfg (pc : Option (Fin 12)) (v p sign : Bool)
    (src out : List Bool) : Cfg 3 2 12 :=
  ⟨pc, counterRegs v p sign, counterStacks src out⟩

private theorem start (v p z : Bool) (src out : List Bool) :
    Trace literalProgram 2 (cfg (some 0) v p z src out)
      (cfg (some 2) false p z src (false :: out)) := by
  refine .cons (b := cfg (some 1) false p z src out) ?_
    (.cons ?_ (.refl _)) <;> simp [step, cfg, execInstr]

private theorem pairStep (v p z : Bool) (src out : List Bool) :
    Trace literalProgram 7 (cfg (some 2) v p z (true :: true :: src) out)
      (cfg (some 2) true true z src (true :: out)) := by
  refine .cons (b := cfg (some 3) true true z (true :: src) out) ?_
    (.cons (b := cfg (some 4) true true z (true :: src) out) ?_
    (.cons (b := cfg (some 5) true true z (true :: src) out) ?_
    (.cons (b := cfg (some 6) true true z src out) ?_
    (.cons (b := cfg (some 7) true true z src out) ?_
    (.cons (b := cfg (some 8) true true z src out) ?_
    (.cons ?_ (.refl _))))))) <;> simp [step, cfg, execInstr, readRegs]

private theorem evenEnd (v p z : Bool) (src out : List Bool) :
    Trace literalProgram 5 (cfg (some 2) v p z (false :: src) out)
      (cfg none false true false src out) := by
  refine .cons (b := cfg (some 3) false true z src out) ?_
    (.cons (b := cfg (some 4) false true z src out) ?_
    (.cons (b := cfg (some 9) false true z src out) ?_
    (.cons (b := cfg (some 11) false true false src out) ?_
    (.cons ?_ (.refl _))))) <;> simp [step, cfg, execInstr, readRegs]

private theorem oddEnd (v p z : Bool) (src out : List Bool) :
    Trace literalProgram 8 (cfg (some 2) v p z (true :: false :: src) out)
      (cfg none false true true src out) := by
  refine .cons (b := cfg (some 3) true true z (false :: src) out) ?_
    (.cons (b := cfg (some 4) true true z (false :: src) out) ?_
    (.cons (b := cfg (some 5) true true z (false :: src) out) ?_
    (.cons (b := cfg (some 6) false true z src out) ?_
    (.cons (b := cfg (some 7) false true z src out) ?_
    (.cons (b := cfg (some 10) false true z src out) ?_
    (.cons (b := cfg (some 11) false true true src out) ?_
    (.cons ?_ (.refl _)))))))) <;> simp [step, cfg, execInstr, readRegs]

private theorem scan (j : Nat) (sign v p z : Bool) (src out : List Bool) :
    Trace literalProgram (7*j + if sign then 8 else 5)
      (cfg (some 2) v p z (Encoding.encodeNat (2*j + if sign then 1 else 0) ++ src) out)
      (cfg none false true sign src (List.replicate j true ++ out)) := by
  induction j generalizing v p z out with
  | zero =>
    cases sign
    · simpa [Encoding.encodeNat] using evenEnd v p z src out
    · simpa [Encoding.encodeNat] using oddEnd v p z src out
  | succ j ih =>
    let b := if sign then 1 else 0
    have hin : Encoding.encodeNat (2*(j+1)+b) ++ src =
        true :: true :: (Encoding.encodeNat (2*j+b) ++ src) := by
      rw [show 2*(j+1)+b = 2+(2*j+b) by omega]
      simp only [Encoding.encodeNat, List.replicate_add, List.append_assoc] <;> rfl
    have hout : List.replicate j true ++ true :: out =
        List.replicate (j+1) true ++ out := by
      rw [List.replicate_succ']
      simp
    have ht : 7 + (7*j + if sign then 8 else 5) =
        7*(j+1) + if sign then 8 else 5 := by cases sign <;> simp <;> omega
    have h := (pairStep v p z (Encoding.encodeNat (2*j+b) ++ src) out).trans
      (ih true true z (true :: out))
    change Trace literalProgram _ (cfg (some 2) v p z _ out) _ at h
    rw [hout, ht] at h
    rw [hin]
    exact h

/-- A raw literal's variable word and sign are produced by the actual
finite program. The unread input and prior output are preserved. -/
theorem literal_trace {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (v p z : Bool) (src out : List Bool) :
    Trace literalProgram (2 + (7*l.variable.val + if l.positive then 8 else 5))
      (cfg (some literalProgram.entry) v p z
        (Encoding.encodeNat (Encoding.literalCode l) ++ src) out)
      (cfg none false true l.positive src (Encoding.encodeNat l.variable.val ++ out)) := by
  have h := (start v p z (Encoding.encodeNat (Encoding.literalCode l) ++ src) out).trans
    (scan l.variable.val l.positive false p z src (false :: out))
  simpa only [Encoding.literalCode, Encoding.encodeNat, List.append_assoc,
    List.singleton_append] using h

#print axioms literal_trace

open StructuredCalls

private def literalState (v p z : Bool) (src out : List Bool) :
    StructuredProgram.State 3 2 :=
  ⟨counterRegs v p z, counterStacks src out⟩

private def parserRegs : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

def unframeLiteral : Cmd 3 2 :=
  .call (ProgramLinking.liftProgram ParserProgram.unframeProgram
    parserRegs (id : Fin 2 → Fin 2))

def readLiteral : Cmd 3 2 := .seq unframeLiteral (.call literalProgram)

/-- Consume one literal field in the real clause encoding. The parser
restores its payload in source orientation; the decoder then emits the
variable word and sign. The next framed field remains untouched. -/
theorem readLiteral_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (v p z : Bool) (rest : List Bool) :
    Eval readLiteral
      (9*(Encoding.encodeNat (Encoding.literalCode l)).length+7+
        (2+(7*l.variable.val+if l.positive then 8 else 5)))
      (literalState v p z (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l)) ++ rest) [])
      (literalState false true l.positive rest (Encoding.encodeNat l.variable.val)) := by
  let bits := Encoding.encodeNat (Encoding.literalCode l)
  let a := literalState v p z (Encoding.frame bits ++ rest) []
  let b := literalState false false z (bits ++ rest) []
  let c : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false false, ParserProgram.pair (bits ++ rest) []⟩
  let aLocal : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair v p, ParserProgram.pair (Encoding.frame bits ++ rest) []⟩
  have ha : projectState parserRegs id a = aLocal := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have h : Trace ParserProgram.unframeProgram (9*bits.length+7)
      ((projectState parserRegs id a).withPC (some ParserProgram.unframeProgram.entry))
      (c.withPC none) := by
    rw [ha]
    exact ParserProgram.unframe_trace bits rest v p
  have hu := eval_call_from_state ParserProgram.unframeProgram parserRegs id a
    parserRegs.injective Function.injective_id h
  have hb : embedState parserRegs id a c = b := by
    apply embedState_eq_of_ports _ _ _ _ _ parserRegs.injective Function.injective_id
    · intro i; fin_cases i <;> rfl
    · intro i hi
      fin_cases i
      · exact False.elim (hi ⟨0,rfl⟩)
      · exact False.elim (hi ⟨1,rfl⟩)
      · rfl
    · intro i; fin_cases i <;> rfl
    · intro i hi
      exact False.elim (hi ⟨i,rfl⟩)
  rw [hb] at hu
  have hd : Eval (.call literalProgram)
      (2+(7*l.variable.val+if l.positive then 8 else 5)) b
      (literalState false true l.positive rest (Encoding.encodeNat l.variable.val)) :=
    Eval.call _ (by
      have h := literal_trace l false false z rest []
      rw [List.append_nil] at h
      have hi : b.withPC (some literalProgram.entry) =
          cfg (some literalProgram.entry) false false z (bits ++ rest) [] := by
        rfl
      have ho : (literalState false true l.positive rest
          (Encoding.encodeNat l.variable.val)).withPC (none : Option (Fin 12)) =
          cfg none false true l.positive rest (Encoding.encodeNat l.variable.val) := by
        rfl
      rw [hi, ho]
      exact h)
  exact hu.seq hd

#print axioms readLiteral_eval


/-! The numbering step shares the raw literal representation. Stack 2
contains twice the current occurrence index in unary (without a terminator).
The signed replacement word goes to stack 3; stack 1 retains the original
variable, so later group construction does not need to decode the source twice. -/
open StackRoutines

private def numberState (v p z : Bool) (src original marks numbered tmp : List Bool) :
    StructuredProgram.State 3 5 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp]⟩

private def atom (a : StructuredProgram.Atom 3 5) : Cmd 3 5 := .base (.atom a)

def seedNumber : Cmd 3 5 :=
  .seq (atom (.set 0 false))
    (.seq (atom (.push 3 0))
      (.ite 2 (atom (.push 3 2)) (.base .skip)))

def copyNumber : Cmd 3 5 :=
  .call (copyProgram 2 3 4 0 1)

def advanceNumber : Cmd 3 5 :=
  .seq (atom (.set 0 true))
    (.seq (atom (.push 2 0)) (atom (.push 2 0)))

def numberLiteral : Cmd 3 5 :=
  .seq seedNumber (.seq copyNumber advanceNumber)

private theorem seed_eval (v p z : Bool) (src original marks : List Bool) :
    Eval seedNumber (2 + (if z then 2 else 1))
      (numberState v p z src original marks [] [])
      (numberState false p z src original marks (Encoding.encodeNat (if z then 1 else 0)) []) := by
  let a := numberState v p z src original marks [] []
  let b := numberState false p z src original marks [] []
  let c := numberState false p z src original marks [false] []
  have hset : Eval (atom (.set 0 false)) 1 a b := by
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    change Eval (.base _) _ _ _
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · rfl
  have hpush : Eval (atom (.push 3 0)) 1 b c := by
    have h := StructuredProgram.Eval.atom (.push (3 : Fin 5) (0 : Fin 3)) b
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  cases z
  · exact hset.seq (hpush.seq (Eval.ite_false rfl (.base (.skip _))))
  · have hp : Eval (atom (.push 3 2)) 1 c
        (numberState false p true src original marks [true,false] []) := by
      have h := StructuredProgram.Eval.atom (.push (3 : Fin 5) (2 : Fin 3)) c
      apply Eval.base
      convert h using 1
      apply congrArg₂ StructuredProgram.State.mk
      · rfl
      · funext i; fin_cases i <;> rfl
    exact hset.seq (hpush.seq (Eval.ite_true rfl hp))

private theorem copy_eval (p z : Bool) (src original marks word : List Bool) :
    Eval copyNumber (7*marks.length+5)
      (numberState false p z src original marks word [])
      (numberState false false z src original marks (marks++word) []) := by
  let a := numberState false p z src original marks word []
  have h := ListRegisterProgram.copy_run (2 : Fin 5) 3 4 (0 : Fin 3) 1
    (by decide) (by decide) (by decide) (by decide) a.regs a.stacks (by rfl)
  have he : (⟨readRegs a.regs 0 1 none, copyStacks 2 3 a.stacks⟩ :
      StructuredProgram.State 3 5) =
      numberState false false z src original marks (marks++word) [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  have hc : Eval copyNumber (7*marks.length+5) a
      ⟨readRegs a.regs 0 1 none, copyStacks 2 3 a.stacks⟩ :=
    Eval.call _ h
  rw [he] at hc
  exact hc

private theorem advance_eval (z : Bool) (src original marks word : List Bool) :
    Eval advanceNumber 3
      (numberState false false z src original marks word [])
      (numberState true false z src original (true::true::marks) word []) := by
  let a := numberState false false z src original marks word []
  let b := numberState true false z src original marks word []
  let c := numberState true false z src original (true::marks) word []
  have hset : Eval (atom (.set 0 true)) 1 a b := by
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) true) a
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext i; fin_cases i <;> rfl
    · rfl
  have hpush (ms : List Bool) : Eval (atom (.push 2 0)) 1
      (numberState true false z src original ms word [])
      (numberState true false z src original (true::ms) word []) := by
    have h := StructuredProgram.Eval.atom (.push (2 : Fin 5) (0 : Fin 3))
      (numberState true false z src original ms word [])
    apply Eval.base
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  exact hset.seq ((hpush marks).seq (hpush (true::marks)))

/-- The actual numbering step emits the signed literal for the current
occurrence index, advances that index once, and preserves both the original
identifier and unread source. No runtime arithmetic oracle. -/
theorem numberLiteral_eval (i : Nat) (v p z : Bool) (src original : List Bool) :
    ∃ t ≤ 14*i+12, Eval numberLiteral t
      (numberState v p z src original (List.replicate (2*i) true) [] [])
      (numberState true false z src original (List.replicate (2*(i+1)) true)
        (Encoding.encodeNat (2*i+if z then 1 else 0)) []) := by
  let ms := List.replicate (2*i) true
  let word := Encoding.encodeNat (if z then 1 else 0)
  have h := (seed_eval v p z src original ms).seq
    ((copy_eval p z src original ms word).seq (advance_eval z src original ms (ms++word)))
  have hms : true::true::ms = List.replicate (2*(i+1)) true := by
    rw [show 2*(i+1)=2+2*i by omega]
    simp only [List.replicate_add] <;> rfl
  have hw : ms++word = Encoding.encodeNat (2*i+if z then 1 else 0) := by
    simp only [ms,word,Encoding.encodeNat,List.replicate_add,List.append_assoc]
  rw [hms,hw] at h
  refine ⟨_,?_,h⟩
  simp only [ms,List.length_replicate]
  cases z <;> simp <;> omega

#print axioms numberLiteral_eval


/-- The decoder is called with the retained numbering counter outside
its footprint. The compiled read command is fixed independently of the
input dimension and occurrence number. -/
private def readStack : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)

def readNumberedLiteral : Cmd 3 5 :=
  .seq (.call (ProgramLinking.liftProgram (compiled readLiteral 0 1)
    (id : Fin 3 → Fin 3) readStack)) numberLiteral

/-- Actual source field to numbered literal, on one machine execution.
The unchanged original identifier is available for grouping. -/
theorem readNumberedLiteral_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (v p z : Bool) (rest : List Bool) :
    ∃ t ≤ 9*(Encoding.encodeNat (Encoding.literalCode l)).length +
        7*l.variable.val + 14*i + 30,
      Eval readNumberedLiteral t
        (numberState v p z
          (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l)) ++ rest)
          [] (List.replicate (2*i) true) [] [])
        (numberState true false l.positive rest
          (Encoding.encodeNat l.variable.val) (List.replicate (2*(i+1)) true)
          (Encoding.encodeNat (2*i+if l.positive then 1 else 0)) []) := by
  let bits := Encoding.encodeNat (Encoding.literalCode l)
  let marks := List.replicate (2*i) true
  let a := numberState v p z (Encoding.frame bits ++ rest) [] marks [] []
  let b := numberState false true l.positive rest
    (Encoding.encodeNat l.variable.val) marks [] []
  let al := literalState v p z (Encoding.frame bits ++ rest) []
  let bl := literalState false true l.positive rest (Encoding.encodeNat l.variable.val)
  have ha : projectState id readStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id readStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id readStack.injective
    · intro j; rfl
    · intro j hj
      exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · rfl
      · rfl
  have hread := compiled_halt_trace (readLiteral_eval l v p z rest) 0 1
  change Trace (compiled readLiteral 0 1) _
    (al.withPC (some (compiled readLiteral 0 1).entry)) (bl.withPC none) at hread
  rw [← ha] at hread
  have hfirst := eval_call_from_state (compiled readLiteral 0 1)
    id readStack a Function.injective_id readStack.injective hread
  rw [hb] at hfirst
  obtain ⟨t,ht,hn⟩ := numberLiteral_eval i false true l.positive rest
    (Encoding.encodeNat l.variable.val)
  refine ⟨_,?_,hfirst.seq hn⟩
  cases hsign : l.positive <;> simp only [hsign, Bool.false_eq_true, if_false, if_true] <;> omega

#print axioms readNumberedLiteral_eval


/-! Complete literal-list traversal. Two reversed record accumulators retain
the replacement row and all original IDs; record reversal is the existing
normalizer's operation. Empty rows consume their terminator and emit no
literal records. -/
open SubexpNormalizeProgram (filterState emitRecordProgram emitRecord_trace)

def emitWord : Cmd 3 4 :=
  .seq (.call (transferProgram 0 3 0 1)) (.call emitRecordProgram)

theorem emitWord_eval (word work acc : List Bool) (v p z : Bool) :
    Eval emitWord (3*word.length+3+(5*word.length+7))
      (filterState v p z word work acc [])
      (filterState true false z [] work (true::(Encoding.frame word++acc)) []) := by
  let a := filterState v p z word work acc []
  let b := filterState false false z [] work acc word.reverse
  have h := ListRegisterProgram.transfer_run (0 : Fin 4) 3 (0 : Fin 3) 1
    (by decide) (by decide) a.regs a.stacks
  have he : (⟨readRegs a.regs 0 1 none, transferStacks 0 3 a.stacks⟩ :
      StructuredProgram.State 3 4) = b := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> simp [a,b,filterState,transferStacks]
  have hmove : Eval (.call (transferProgram 0 3 0 1)) (3*word.length+3) a
      ⟨readRegs a.regs 0 1 none, transferStacks 0 3 a.stacks⟩ :=
    Eval.call _ h
  rw [he] at hmove
  exact hmove.seq (.call _ (emitRecord_trace word [] work acc false false z))

private def rowState (v p z : Bool) (src original marks numbered tmp row orig : List Bool) :
    StructuredProgram.State 3 7 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp,row,orig]⟩

private def numberStack : Fin 5 ↪ Fin 7 := Fin.castLEEmb (by decide)
private def numberedEmitStack : Fin 4 ↪ Fin 7 where
  toFun := ![3,2,5,4]
  inj' := by decide
private def originalEmitStack : Fin 4 ↪ Fin 7 where
  toFun := ![1,2,6,4]
  inj' := by decide

private def readNumberedAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled readNumberedLiteral 0 3)
    (id : Fin 3 → Fin 3) numberStack)
private def emitNumberedAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled emitWord 0 2)
    (id : Fin 3 → Fin 3) numberedEmitStack)
private def emitOriginalAt : Cmd 3 7 :=
  .call (ProgramLinking.liftProgram (compiled emitWord 0 2)
    (id : Fin 3 → Fin 3) originalEmitStack)

/-- Both physical records are emitted before proceeding to the next
literal. No intermediate semantic list of occurrences is supplied. -/
def visitLiteral : Cmd 3 7 :=
  .seq readNumberedAt (.seq emitNumberedAt emitOriginalAt)

private theorem readNumberedAt_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (v p z : Bool) (rest row orig : List Bool) :
    ∃ t ≤ 9*(Encoding.encodeNat (Encoding.literalCode l)).length +
        7*l.variable.val+14*i+31,
      Eval readNumberedAt t
        (rowState v p z (Encoding.frame (Encoding.encodeNat (Encoding.literalCode l))++rest)
          [] (List.replicate (2*i) true) [] [] row orig)
        (rowState true false l.positive rest (Encoding.encodeNat l.variable.val)
          (List.replicate (2*(i+1)) true)
          (Encoding.encodeNat (2*i+if l.positive then 1 else 0)) [] row orig) := by
  let src := Encoding.frame (Encoding.encodeNat (Encoding.literalCode l))++rest
  let marks := List.replicate (2*i) true
  let marks' := List.replicate (2*(i+1)) true
  let original := Encoding.encodeNat l.variable.val
  let word := Encoding.encodeNat (2*i+if l.positive then 1 else 0)
  let a := rowState v p z src [] marks [] [] row orig
  let b := rowState true false l.positive rest original marks' word [] row orig
  let al := numberState v p z src [] marks [] []
  let bl := numberState true false l.positive rest original marks' word []
  have ha : projectState id numberStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id numberStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id numberStack.injective
    · intro j; rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨4,rfl⟩)
      · rfl
      · rfl
  obtain ⟨t,ht,h⟩ := readNumberedLiteral_eval l i v p z rest
  have htrace := compiled_halt_trace h 0 3
  change Trace (compiled readNumberedLiteral 0 3) _
    (al.withPC (some (compiled readNumberedLiteral 0 3).entry)) (bl.withPC none) at htrace
  rw [← ha] at htrace
  have he := eval_call_from_state (compiled readNumberedLiteral 0 3)
    id numberStack a Function.injective_id numberStack.injective htrace
  rw [hb] at he
  exact ⟨t+1,by omega,he⟩

private theorem emitNumberedAt_eval (src original marks word row orig : List Bool)
    (v p z : Bool) :
    Eval emitNumberedAt (3*word.length+3+(5*word.length+7)+1)
      (rowState v p z src original marks word [] row orig)
      (rowState true false z src original marks [] []
        (true::(Encoding.frame word++row)) orig) := by
  let a := rowState v p z src original marks word [] row orig
  let b := rowState true false z src original marks [] []
    (true::(Encoding.frame word++row)) orig
  let al := filterState v p z word marks row []
  let bl := filterState true false z [] marks (true::(Encoding.frame word++row)) []
  have ha : projectState id numberedEmitStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id numberedEmitStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id numberedEmitStack.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)
      · rfl
  have h := compiled_halt_trace (emitWord_eval word marks row v p z) 0 2
  change Trace (compiled emitWord 0 2) _
    (al.withPC (some (compiled emitWord 0 2).entry)) (bl.withPC none) at h
  rw [← ha] at h
  have he := eval_call_from_state (compiled emitWord 0 2) id numberedEmitStack a
    Function.injective_id numberedEmitStack.injective h
  rw [hb] at he
  exact he

private theorem emitOriginalAt_eval (src original marks row orig : List Bool)
    (v p z : Bool) :
    Eval emitOriginalAt (3*original.length+3+(5*original.length+7)+1)
      (rowState v p z src original marks [] [] row orig)
      (rowState true false z src [] marks [] [] row
        (true::(Encoding.frame original++orig))) := by
  let a := rowState v p z src original marks [] [] row orig
  let b := rowState true false z src [] marks [] [] row (true::(Encoding.frame original++orig))
  let al := filterState v p z original marks orig []
  let bl := filterState true false z [] marks (true::(Encoding.frame original++orig)) []
  have ha : projectState id originalEmitStack a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have hb : embedState id originalEmitStack a bl = b := by
    apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id originalEmitStack.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨3,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨2,rfl⟩)
  have h := compiled_halt_trace (emitWord_eval original marks orig v p z) 0 2
  change Trace (compiled emitWord 0 2) _
    (al.withPC (some (compiled emitWord 0 2).entry)) (bl.withPC none) at h
  rw [← ha] at h
  have he := eval_call_from_state (compiled emitWord 0 2) id originalEmitStack a
    Function.injective_id originalEmitStack.injective h
  rw [hb] at he
  exact he

def numberedWord (i : Nat) (sign : Bool) : List Bool :=
  Encoding.encodeNat (2*i+if sign then 1 else 0)
def originalWord {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) : List Bool :=
  Encoding.encodeNat l.variable.val
private def rawWord {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) : List Bool :=
  Encoding.encodeNat (Encoding.literalCode l)

def literalVisitCost {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) (i : Nat) : Nat :=
  9*(rawWord l).length+7*l.variable.val+14*i+31+
  (3*(numberedWord i l.positive).length+3+(5*(numberedWord i l.positive).length+7)+1)+
  (3*(originalWord l).length+3+(5*(originalWord l).length+7)+1)

theorem visitLiteral_eval {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (v p z : Bool) (rest row orig : List Bool) :
    ∃ t ≤ literalVisitCost l i,
      Eval visitLiteral t
        (rowState v p z (Encoding.frame (rawWord l)++rest)
          [] (List.replicate (2*i) true) [] [] row orig)
        (rowState true false l.positive rest [] (List.replicate (2*(i+1)) true) [] []
          (true::(Encoding.frame (numberedWord i l.positive)++row))
          (true::(Encoding.frame (originalWord l)++orig))) := by
  obtain ⟨t,ht,hr⟩ := readNumberedAt_eval l i v p z rest row orig
  have hn := emitNumberedAt_eval rest (originalWord l) (List.replicate (2*(i+1)) true)
    (numberedWord i l.positive) row orig true false l.positive
  have ho := emitOriginalAt_eval rest (originalWord l) (List.replicate (2*(i+1)) true)
    (true::(Encoding.frame (numberedWord i l.positive)++row)) orig true false l.positive
  refine ⟨_,?_,hr.seq (hn.seq ho)⟩
  unfold literalVisitCost rawWord at *
  omega

private def popRowTag : Cmd 3 7 := .base (.atom (.pop 0 0 1))
private theorem popRowTag_eval (tag v p z : Bool)
    (src marks row orig : List Bool) :
    Eval popRowTag 1
      (rowState v p z (tag::src) [] marks [] [] row orig)
      (rowState tag true z src [] marks [] [] row orig) := by
  apply Eval.base
  have h := StructuredProgram.Eval.atom (.pop (0 : Fin 7) (0 : Fin 3) 1)
    (rowState v p z (tag::src) [] marks [] [] row orig)
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

def rowLoop : Cmd 3 7 := .while 0 (.seq visitLiteral popRowTag)
def visitRow : Cmd 3 7 := .seq popRowTag rowLoop

def numberedWords {n : Nat} : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) → Nat → List (List Bool)
  | [], _ => []
  | l::ls, i => numberedWord i l.positive :: numberedWords ls (i+1)

def rowCost {n : Nat} : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) → Nat → Nat
  | [], _ => 2
  | l::ls, i => literalVisitCost l i + rowCost ls (i+1) + 2

/-- Row-loop input has already consumed its next tag. -/
private def rowCursor {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (suffix : List Bool) :
    List Bool :=
  match ls with
  | [] => suffix
  | l::ls => Encoding.frame (rawWord l)++Encoding.encodeList rawWord ls++suffix

private theorem rowLoop_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (z : Bool) (suffix : List Bool) (row orig : List (List Bool)) :
    ∃ t z', t+1 ≤ rowCost ls i ∧
      Eval rowLoop t
        (rowState (!ls.isEmpty) true z (rowCursor ls suffix)
          [] (List.replicate (2*i) true) [] []
          (Encoding.encodeList id row) (Encoding.encodeList id orig))
        (rowState false true z' suffix []
          (List.replicate (2*(i+ls.length)) true) [] []
          (Encoding.encodeList id ((numberedWords ls i).reverse++row))
          (Encoding.encodeList id ((ls.map originalWord).reverse++orig))) := by
  induction ls generalizing i z row orig with
  | nil =>
    exact ⟨1,z,by simp [rowCost],Eval.while_false rfl⟩
  | cons l ls ih =>
    let rest := Encoding.encodeList rawWord ls++suffix
    let nw := numberedWord i l.positive
    let ow := originalWord l
    obtain ⟨t,ht,hvisit⟩ := visitLiteral_eval l i true true z rest
      (Encoding.encodeList id row) (Encoding.encodeList id orig)
    have hpop : Eval popRowTag 1
        (rowState true false l.positive rest [] (List.replicate (2*(i+1)) true) [] []
          (Encoding.encodeList id (nw::row)) (Encoding.encodeList id (ow::orig)))
        (rowState (!ls.isEmpty) true l.positive (rowCursor ls suffix) []
          (List.replicate (2*(i+1)) true) [] []
          (Encoding.encodeList id (nw::row)) (Encoding.encodeList id (ow::orig))) := by
      cases ls with
      | nil => exact popRowTag_eval false true false l.positive suffix _ _ _
      | cons a as =>
        simpa only [rest, rowCursor, List.isEmpty_cons, Bool.not_false,
          Encoding.encodeList, List.cons_append, List.append_assoc] using
          popRowTag_eval true true false l.positive
            (Encoding.frame (rawWord a)++Encoding.encodeList rawWord as++suffix) _ _ _
    obtain ⟨u,z',hu,hloop⟩ := ih (i+1) l.positive (nw::row) (ow::orig)
    have hbody := hvisit.seq hpop
    have hwhole := Eval.while_true (test := (0 : Fin 3)) rfl hbody hloop
    refine ⟨t+1+u+1,z',?_,?_⟩
    · simp only [rowCost] at *; omega
    · have hi : i+1+ls.length = i+(l::ls).length := by simp; omega
      rw [hi] at hwhole
      simpa only [rowLoop, rowCursor, List.isEmpty_cons, Bool.not_false,
        numberedWords, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append, nw, ow, rest] using hwhole

/-- All literal positions are visited in original order, including duplicates.
The terminating tag is consumed even for an empty row. The retained
counter and the two reverse accumulators are exact, not preloaded. -/
theorem visitRow_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (v p z : Bool) (suffix : List Bool)
    (row orig : List (List Bool)) :
    ∃ t z', t ≤ rowCost ls i ∧
      Eval visitRow t
        (rowState v p z (Encoding.encodeList rawWord ls++suffix)
          [] (List.replicate (2*i) true) [] []
          (Encoding.encodeList id row) (Encoding.encodeList id orig))
        (rowState false true z' suffix []
          (List.replicate (2*(i+ls.length)) true) [] []
          (Encoding.encodeList id ((numberedWords ls i).reverse++row))
          (Encoding.encodeList id ((ls.map originalWord).reverse++orig))) := by
  have hpop : Eval popRowTag 1
      (rowState v p z (Encoding.encodeList rawWord ls++suffix)
        [] (List.replicate (2*i) true) [] []
        (Encoding.encodeList id row) (Encoding.encodeList id orig))
      (rowState (!ls.isEmpty) true z (rowCursor ls suffix)
        [] (List.replicate (2*i) true) [] []
        (Encoding.encodeList id row) (Encoding.encodeList id orig)) := by
    cases ls with
    | nil => exact popRowTag_eval false v p z suffix _ _ _
    | cons l ls =>
      simpa only [rowCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
        List.cons_append,List.append_assoc] using
        popRowTag_eval true v p z
          (Encoding.frame (rawWord l)++Encoding.encodeList rawWord ls++suffix) _ _ _
  obtain ⟨t,z',ht,h⟩ := rowLoop_eval ls i z suffix row orig
  exact ⟨1+t,z',by omega,hpop.seq h⟩

#print axioms visitLiteral_eval
#print axioms visitRow_eval


/-! Outer row-list traversal. The row-local reverse accumulator is restored
before being emitted as one record, including the empty-clause record.
The original-ID accumulator is retained across all row calls. -/
open SubexpNormalizeProgram (reverseRecordsCmd reverseRecords_eval reverseRecords_budget)
private abbrev Data10 := StructuredProgram.State 3 10
private abbrev Code10 := Cmd 3 10
def state10 (v p z : Bool) (src original marks numbered tmp row orig
    formula rowTmp rows : List Bool) : Data10 :=
  ⟨counterRegs v p z, ![src,original,marks,numbered,tmp,row,orig,formula,rowTmp,rows]⟩

private def lift10 {m : Nat} (c : Cmd 3 m) (input output : Fin m)
    (ports : Fin m ↪ Fin 10) : Code10 :=
  .call (ProgramLinking.liftProgram (compiled c input output)
    (id : Fin 3 → Fin 3) ports)

private theorem lift10_eval {m t : Nat} {c : Cmd 3 m} {a b : StructuredProgram.State 3 m}
    (h : Eval c t a b) (input output : Fin m) (ports : Fin m ↪ Fin 10)
    (d e : Data10) (ha : projectState id ports d = a)
    (hb : embedState id ports d b = e) :
    Eval (lift10 c input output ports) (t+1) d e := by
  have htrace := compiled_halt_trace h input output
  rw [← ha] at htrace
  have he := eval_call_from_state (compiled c input output) id ports d
    Function.injective_id ports.injective htrace
  rw [hb] at he
  unfold lift10
  exact he

private def rowPorts : Fin 7 ↪ Fin 10 := Fin.castLEEmb (by decide)
private def reverseRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![5,2,8,4]
  inj' := by decide
private def emitRowPorts : Fin 4 ↪ Fin 10 where
  toFun := ![8,2,9,4]
  inj' := by decide
private def frameRowPorts : Fin 2 ↪ Fin 10 where
  toFun := ![7,8]
  inj' := by decide

private def loadRow : Code10 :=
  .seq (.call (ProgramLinking.liftProgram ParserProgram.frameProgram
    parserRegs frameRowPorts)) (.call (transferProgram 8 0 0 1))

set_option maxHeartbeats 400000 in
private theorem loadRow_eval (v p z : Bool)
    (bits tail marks orig rows : List Bool) :
    Eval loadRow (6*bits.length+4+(3*bits.length+3))
      (state10 v p z [] [] marks [] [] [false] orig (Encoding.frame bits++tail) [] rows)
      (state10 false false z bits [] marks [] [] [false] orig tail [] rows) := by
  let a := state10 v p z [] [] marks [] [] [false] orig (Encoding.frame bits++tail) [] rows
  let b := state10 false true z [] [] marks [] [] [false] orig tail bits.reverse rows
  let c : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true,ParserProgram.pair tail bits.reverse⟩
  let al : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair v p,ParserProgram.pair (Encoding.frame bits++tail) []⟩
  have ha : projectState parserRegs frameRowPorts a = al := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  have ht : Trace ParserProgram.frameProgram (6*bits.length+4)
      ((projectState parserRegs frameRowPorts a).withPC (some ParserProgram.frameProgram.entry))
      (c.withPC none) := by
    rw [ha]
    change Trace ParserProgram.frameProgram (6*bits.length+4)
      (ParserProgram.cfg (some 0) v p (Encoding.frame bits++tail) [])
      (ParserProgram.cfg none false true tail bits.reverse)
    have h := ParserProgram.frame_trace bits tail [] v p
    rw [List.append_nil] at h
    exact h
  have hb : embedState parserRegs frameRowPorts a c = b := by
    apply embedState_eq_of_ports _ _ _ _ _ parserRegs.injective frameRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; fin_cases j
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
  have hf := eval_call_from_state ParserProgram.frameProgram parserRegs frameRowPorts a
    parserRegs.injective frameRowPorts.injective ht
  rw [hb] at hf
  let e := state10 false false z bits [] marks [] [] [false] orig tail [] rows
  have he : (⟨readRegs b.regs 0 1 none, transferStacks 8 0 b.stacks⟩ : Data10) = e := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> simp [b,e,state10,transferStacks]
  have hm : Eval (.call (transferProgram 8 0 0 1)) (3*bits.length+3) b
      ⟨readRegs b.regs 0 1 none, transferStacks 8 0 b.stacks⟩ := by
    have h := ListRegisterProgram.transfer_run (8 : Fin 10) 0 (0 : Fin 3) 1
      (by decide) (by decide) b.regs b.stacks
    apply Eval.call
    simpa only [show (b.stacks 8).length = bits.length by simp [b,state10]] using h
  rw [he] at hm
  unfold loadRow
  exact hf.seq hm

private def runRowAt : Code10 := lift10 visitRow 0 5 rowPorts
set_option maxHeartbeats 400000 in
private theorem runRowAt_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (z : Bool) (orig : List (List Bool)) (tail rows : List Bool) :
    ∃ t z', t ≤ rowCost ls i+1 ∧
      Eval runRowAt t
        (state10 false false z (Encoding.encodeList rawWord ls) []
          (List.replicate (2*i) true) [] [] [false] (Encoding.encodeList id orig) tail [] rows)
        (state10 false true z' [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] (Encoding.encodeList id (numberedWords ls i).reverse)
          (Encoding.encodeList id ((ls.map originalWord).reverse++orig)) tail [] rows) := by
  obtain ⟨t,z',ht,h⟩ := visitRow_eval ls i false false z [] [] orig
  simp only [List.append_nil] at h
  refine ⟨t+1,z',by omega,?_⟩
  unfold runRowAt
  apply lift10_eval (c := visitRow) h 0 5 rowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id rowPorts.injective
    · intro j; rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj; fin_cases j <;> first
      | rfl
      | exact False.elim (hj ⟨0,rfl⟩)
      | exact False.elim (hj ⟨1,rfl⟩)
      | exact False.elim (hj ⟨2,rfl⟩)
      | exact False.elim (hj ⟨3,rfl⟩)
      | exact False.elim (hj ⟨4,rfl⟩)
      | exact False.elim (hj ⟨5,rfl⟩)
      | exact False.elim (hj ⟨6,rfl⟩)

private def atom10 (a : StructuredProgram.Atom 3 10) : Code10 := .base (.atom a)
private def seedRowTmp : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 8 0))
private def reverseRow : Code10 := lift10 reverseRecordsCmd 0 2 reverseRowPorts
private def emitRow : Code10 := lift10 emitWord 0 2 emitRowPorts
private def seedRow : Code10 := .seq (atom10 (.set 0 false)) (atom10 (.push 5 0))

private theorem seedRowTmp_eval (p z : Bool) (marks row orig tail rows : List Bool) :
    Eval seedRowTmp 2
      (state10 false p z [] [] marks [] [] row orig tail [] rows)
      (state10 false p z [] [] marks [] [] row orig tail [false] rows) := by
  let a := state10 false p z [] [] marks [] [] row orig tail [] rows
  have hset : Eval (atom10 (.set 0 false)) 1 a a := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · rfl
  have hp : Eval (atom10 (.push 8 0)) 1 a
      (state10 false p z [] [] marks [] [] row orig tail [false] rows) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push (8 : Fin 10) (0 : Fin 3)) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  exact hset.seq hp

set_option maxHeartbeats 400000 in
private theorem reverseRow_eval (records : List (List Bool)) (p z : Bool)
    (marks orig tail rows : List Bool) :
    ∃ t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records.reverse,
      Eval reverseRow t
        (state10 false p z [] [] marks [] [] (Encoding.encodeList id records.reverse)
          orig tail [false] rows)
        (state10 false true false [] [] marks [] [] [] orig tail
          (Encoding.encodeList id records) rows) := by
  obtain ⟨t,ht,h⟩ := reverseRecords_eval records.reverse [] [] marks false p z
  simp only [List.append_nil,List.reverse_reverse] at h
  refine ⟨t+1,by omega,?_⟩
  unfold reverseRow
  apply lift10_eval (c := reverseRecordsCmd) h 0 2 reverseRowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id reverseRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨3,rfl⟩)
      · exact False.elim (hj ⟨0,rfl⟩)
      · rfl
      · rfl
      · exact False.elim (hj ⟨2,rfl⟩)
      · rfl

set_option maxHeartbeats 400000 in
private theorem emitRow_eval (word marks orig tail rows : List Bool) :
    Eval emitRow (3*word.length+3+(5*word.length+7)+1)
      (state10 false true false [] [] marks [] [] [] orig tail word rows)
      (state10 true false false [] [] marks [] [] [] orig tail []
        (true::(Encoding.frame word++rows))) := by
  unfold emitRow
  apply lift10_eval (c := emitWord) (emitWord_eval word marks rows false true false) 0 2 emitRowPorts
  · apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j <;> rfl
  · apply embedState_eq_of_ports _ _ _ _ _ Function.injective_id emitRowPorts.injective
    · intro j; fin_cases j <;> rfl
    · intro j hj; exact False.elim (hj ⟨j,rfl⟩)
    · intro j; fin_cases j <;> rfl
    · intro j hj
      fin_cases j
      · rfl
      · rfl
      · exact False.elim (hj ⟨1,rfl⟩)
      · rfl
      · exact False.elim (hj ⟨3,rfl⟩)
      · rfl
      · rfl
      · rfl
      · exact False.elim (hj ⟨0,rfl⟩)
      · exact False.elim (hj ⟨2,rfl⟩)

private theorem seedRow_eval (marks orig tail rows : List Bool) :
    Eval seedRow 2
      (state10 true false false [] [] marks [] [] [] orig tail [] rows)
      (state10 false false false [] [] marks [] [] [false] orig tail [] rows) := by
  let a := state10 true false false [] [] marks [] [] [] orig tail [] rows
  let b := state10 false false false [] [] marks [] [] [] orig tail [] rows
  have hs : Eval (atom10 (.set 0 false)) 1 a b := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.set (0 : Fin 3) false) a
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · rfl
  have hp : Eval (atom10 (.push 5 0)) 1 b
      (state10 false false false [] [] marks [] [] [false] orig tail [] rows) := by
    apply Eval.base
    have h := StructuredProgram.Eval.atom (.push (5 : Fin 10) (0 : Fin 3)) b
    convert h using 1
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j <;> rfl
  exact hs.seq hp

def visitFormulaRow : Code10 :=
  .seq loadRow (.seq runRowAt (.seq seedRowTmp (.seq reverseRow (.seq emitRow seedRow))))

def rawRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) : List Bool :=
  Encoding.encodeList rawWord ls
def numberedRow {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : List Bool :=
  Encoding.encodeList id (numberedWords ls i)

def formulaRowCost {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat) : Nat :=
  9*(rawRow ls).length+7+(rowCost ls i+1)+2+
    (4+RecordPrograms.budget (fun bits => 5*bits.length+12) (numberedWords ls i).reverse)+
    (8*(numberedRow ls i).length+11)+2

set_option maxHeartbeats 400000 in
/-- Measured complete row service including physical frame parsing, the
literal loop, restoration of its output order, and emission of the row.
Even an empty row becomes one genuine record in the outer accumulator. -/
theorem visitFormulaRow_eval {n : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) (i : Nat)
    (v p z : Bool) (orig rows : List (List Bool)) (tail : List Bool) :
    ∃ t ≤ formulaRowCost ls i,
      Eval visitFormulaRow t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.frame (rawRow ls)++tail) []
          (Encoding.encodeList id rows))
        (state10 false false false [] [] (List.replicate (2*(i+ls.length)) true)
          [] [] [false] (Encoding.encodeList id ((ls.map originalWord).reverse++orig))
          tail [] (Encoding.encodeList id (numberedRow ls i::rows))) := by
  let marks := List.replicate (2*(i+ls.length)) true
  let os := Encoding.encodeList id ((ls.map originalWord).reverse++orig)
  let rs := Encoding.encodeList id rows
  have hl := loadRow_eval v p z (rawRow ls) tail (List.replicate (2*i) true)
    (Encoding.encodeList id orig) rs
  obtain ⟨tr,z',htr,hr⟩ := runRowAt_eval ls i z orig tail rs
  have hs := seedRowTmp_eval true z' marks
    (Encoding.encodeList id (numberedWords ls i).reverse) os tail rs
  obtain ⟨tv,htv,hv⟩ := reverseRow_eval (numberedWords ls i) true z' marks os tail rs
  have he := emitRow_eval (numberedRow ls i) marks os tail rs
  have hf := seedRow_eval marks os tail (true::(Encoding.frame (numberedRow ls i)++rs))
  unfold visitFormulaRow
  refine ⟨_,?_,hl.seq (hr.seq (hs.seq (hv.seq (he.seq hf))))⟩
  unfold formulaRowCost
  omega

#print axioms visitFormulaRow_eval


private def popFormulaTag : Code10 := atom10 (.pop 7 0 1)

private theorem popFormulaTag_eval (tag v p z : Bool)
    (marks orig tail rows : List Bool) :
    Eval popFormulaTag 1
      (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
      (state10 tag true z [] [] marks [] [] [false] orig tail [] rows) := by
  apply Eval.base
  have h := StructuredProgram.Eval.atom (.pop (7 : Fin 10) (0 : Fin 3) 1)
    (state10 v p z [] [] marks [] [] [false] orig (tag::tail) [] rows)
  convert h using 1
  apply congrArg₂ StructuredProgram.State.mk
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

def formulaLoop : Code10 := .while 0 (.seq visitFormulaRow popFormulaTag)
def visitFormula : Code10 := .seq popFormulaTag formulaLoop

def numberedRows {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → List (List Bool)
  | [],_ => []
  | row::rest,i => numberedRow row i :: numberedRows rest (i+row.length)

def formulaCost {n : Nat} : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))) → Nat → Nat
  | [],_ => 2
  | row::rest,i => formulaRowCost row i + formulaCost rest (i+row.length)+2

private def formulaCursor {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (suffix : List Bool) : List Bool :=
  match F with
  | [] => suffix
  | row::rest => Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix

private theorem formulaLoop_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t+1 ≤ formulaCost F i ∧
      Eval formulaLoop t
        (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  induction F generalizing i z orig rows with
  | nil => exact ⟨1,z,by simp [formulaCost],Eval.while_false rfl⟩
  | cons row F ih =>
    let tail := Encoding.encodeList rawRow F++suffix
    let os := (row.map originalWord).reverse++orig
    let rs := numberedRow row i::rows
    obtain ⟨t,ht,hrow⟩ := visitFormulaRow_eval row i true true z orig rows tail
    have hpop : Eval popFormulaTag 1
        (state10 false false false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) tail [] (Encoding.encodeList id rs))
        (state10 (!F.isEmpty) true false [] [] (List.replicate (2*(i+row.length)) true) [] [] [false]
          (Encoding.encodeList id os) (formulaCursor F suffix) [] (Encoding.encodeList id rs)) := by
      cases F with
      | nil => exact popFormulaTag_eval false false false false _ _ suffix _
      | cons r rest =>
        simpa only [tail,formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
          List.cons_append,List.append_assoc] using
          popFormulaTag_eval true false false false _ _
            (Encoding.frame (rawRow r)++Encoding.encodeList rawRow rest++suffix) _
    obtain ⟨u,z',hu,hloop⟩ := ih (i+row.length) false os rs
    have h := Eval.while_true (test := (0 : Fin 3)) rfl (hrow.seq hpop) hloop
    refine ⟨t+1+u+1,z',?_,?_⟩
    · simp only [formulaCost] at *; omega
    · simpa only [formulaLoop,formulaCursor,List.isEmpty_cons,Bool.not_false,numberedRows,
        List.flatten_cons,List.length_append,List.map_append,List.reverse_append,
        List.reverse_cons,List.append_assoc,List.singleton_append,os,rs,tail,Nat.add_assoc] using h

/-- Traverse the actual nested body word. All original rows, including
empty ones, are emitted in reverse record order; the original ID list
uses precisely the same occurrence order. The later group scan and
final reversal consume these physical outputs. -/
theorem visitFormula_eval {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (v p z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) :
    ∃ t z', t ≤ formulaCost F i ∧
      Eval visitFormula t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
          (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  have hpop : Eval popFormulaTag 1
      (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
        (Encoding.encodeList id rows))
      (state10 (!F.isEmpty) true z [] [] (List.replicate (2*i) true) [] [] [false]
        (Encoding.encodeList id orig) (formulaCursor F suffix) [] (Encoding.encodeList id rows)) := by
    cases F with
    | nil => exact popFormulaTag_eval false v p z _ _ suffix _
    | cons row rest =>
      simpa only [formulaCursor,List.isEmpty_cons,Bool.not_false,Encoding.encodeList,
        List.cons_append,List.append_assoc] using
        popFormulaTag_eval true v p z _ _
          (Encoding.frame (rawRow row)++Encoding.encodeList rawRow rest++suffix) _
  obtain ⟨t,z',ht,h⟩ := formulaLoop_eval F i z suffix orig rows
  exact ⟨1+t,z',by omega,hpop.seq h⟩

#print axioms visitFormula_eval


/-! One coarse shared envelope for the measured numbering/row traversal.
B simultaneously bounds the ambient dimension and the last occurrence index.
The estimates intentionally do not optimize coefficients. -/
private theorem literalVisitCost_le {n B : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))
    (i : Nat) (hn : n ≤ B) (hi : i ≤ B) :
    literalVisitCost l i ≤ 100*(B+1) := by
  have hv := l.variable.isLt
  unfold literalVisitCost rawWord originalWord numberedWord
  simp only [Encoding.length_encodeNat, Encoding.literalCode]
  cases h : l.positive <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> omega

private theorem rowCost_le {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hn : n ≤ B) (hi : i+ls.length ≤ B) :
    rowCost ls i ≤ (100*(B+1)+2)*ls.length+2 := by
  induction ls generalizing i with
  | nil => simp [rowCost]
  | cons l ls ih =>
    have h := literalVisitCost_le l i hn (by simp only [List.length_cons] at hi; omega)
    have ht := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    rw [rowCost,List.length_cons,Nat.mul_succ]
    omega

private theorem numberedWords_sizes {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hi : i+ls.length ≤ B) :
    (numberedWords ls i).length = ls.length ∧
    ∀ w ∈ numberedWords ls i, w.length ≤ 2*(B+1) := by
  induction ls generalizing i with
  | nil => simp [numberedWords]
  | cons l ls ih =>
    have hh := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    refine ⟨by simp only [numberedWords,List.length_cons,hh.1],?_⟩
    intro w hw
    simp only [numberedWords,List.mem_cons] at hw
    rcases hw with rfl | hw
    · unfold numberedWord
      rw [Encoding.length_encodeNat]
      cases h : l.positive <;> simp only [h,Bool.false_eq_true,if_false,if_true] <;>
        simp only [List.length_cons] at hi <;> omega
    · exact hh.2 w hw

private theorem sum_lengths_le (ws : List (List Bool)) (K : Nat)
    (h : ∀ w ∈ ws, w.length ≤ K) :
    (ws.map List.length).sum ≤ K*ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem formulaRowCost_le {n B : Nat} (ls : List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))
    (i : Nat) (hn : n ≤ B) (hi : i+ls.length ≤ B) :
    formulaRowCost ls i ≤ 300*(B+1)*(ls.length+1) := by
  have hraw : (rawRow ls).length ≤ 1+(2*(2*(B+1))+2)*ls.length := by
    apply Encoding.length_encodeList_upper
    intro l hl
    unfold rawWord
    rw [Encoding.length_encodeNat]
    have h := Encoding.literalCode_lt l
    omega
  obtain ⟨hlen,hwords⟩ := numberedWords_sizes ls i hi
  have hnum : (numberedRow ls i).length ≤ 1+(2*(2*(B+1))+2)*ls.length := by
    unfold numberedRow
    have h := Encoding.length_encodeList_upper id (numberedWords ls i) (2*(B+1))
      (fun w hw => hwords w hw)
    rw [hlen] at h
    exact h
  have hsum := sum_lengths_le (numberedWords ls i) (2*(B+1)) hwords
  rw [hlen] at hsum
  have hrow := rowCost_le ls i hn hi
  have hbudget := reverseRecords_budget (numberedWords ls i).reverse
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse,hlen] at hbudget
  unfold formulaRowCost
  rw [hbudget]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

/-- The entire measured formula traversal is quadratic in a common bound
on ambient dimension, occurrences and rows. The starting index can be
nonzero, as required by the nested traversal contract. -/
theorem formulaCost_polynomial {n B : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (hn : n ≤ B) (hi : i+F.flatten.length ≤ B) :
    formulaCost F i ≤ 302*(B+1)*(F.flatten.length+F.length)+2 := by
  induction F generalizing i with
  | nil => simp [formulaCost]
  | cons row F ih =>
    simp only [List.flatten_cons,List.length_append] at hi
    have hr := formulaRowCost_le row i hn (by omega)
    have ht := ih (i+row.length) (by omega)
    have hsmall : 300*(B+1)*(row.length+1)+2 ≤ 302*(B+1)*(row.length+1) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
      omega
    simp only [formulaCost,List.flatten_cons,List.length_append,List.length_cons,
      Nat.mul_add]
    calc
      _ ≤ 302*(B+1)*(row.length+1)+(302*(B+1)*(F.flatten.length+F.length)+2) := by omega
      _ = _ := by ring

#print axioms formulaCost_polynomial

/-- The polynomial envelope bounds the very same execution witness. -/
theorem visitFormula_polynomial {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (v p z : Bool) (suffix : List Bool) (orig rows : List (List Bool)) (B : Nat) (hn : n ≤ B) (hi : i+F.flatten.length ≤ B)
    :
    ∃ t z', t ≤ 302*(B+1)*(F.flatten.length+F.length)+2 ∧
      Eval visitFormula t
        (state10 v p z [] [] (List.replicate (2*i) true) [] [] [false]
          (Encoding.encodeList id orig) (Encoding.encodeList rawRow F++suffix) []
          (Encoding.encodeList id rows))
        (state10 false true z' [] [] (List.replicate (2*(i+F.flatten.length)) true)
          [] [] [false] (Encoding.encodeList id ((F.flatten.map originalWord).reverse++orig))
          suffix [] (Encoding.encodeList id ((numberedRows F i).reverse++rows))) := by
  obtain ⟨t,z',ht,he⟩ := visitFormula_eval F i v p z suffix orig rows
  exact ⟨t,z',ht.trans (formulaCost_polynomial F i hn hi),he⟩

#print axioms visitFormula_polynomial


/-- The actual numbered row records preserve row count and have a
common polynomial physical width, even for repeated or empty rows. -/
theorem numberedRows_sizes {n B : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n))))
    (i : Nat) (hi : i+F.flatten.length ≤ B) :
    (numberedRows F i).length = F.length ∧
      ∀ w ∈ numberedRows F i, w.length ≤ 1+(4*(B+1)+2)*B := by
  induction F generalizing i with
  | nil => simp [numberedRows]
  | cons row F ih =>
    simp only [List.flatten_cons,List.length_append] at hi
    obtain ⟨hn,hw⟩ := numberedWords_sizes row i (by omega : i+row.length ≤ B)
    obtain ⟨hr,hs⟩ := ih (i+row.length) (by omega)
    refine ⟨by simp [numberedRows,hr],?_⟩
    intro w hw'
    simp only [numberedRows,List.mem_cons] at hw'
    rcases hw' with rfl | hm
    · unfold numberedRow
      have hh := Encoding.length_encodeList_upper id (numberedWords row i)
        (2*(B+1)) (fun w h => hw w h)
      rw [hn] at hh
      have hcoef : 2*(2*(B+1))+2 = 4*(B+1)+2 := by omega
      rw [hcoef] at hh
      exact hh.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (by omega : row.length ≤ B)) 1)
    · exact hs w hm

/-- The serialized input dominates both row and literal counts. -/
theorem rawBody_counts_le {n : Nat} (F : List (List (OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)))) :
    F.flatten.length + F.length ≤ (Encoding.encodeList rawRow F).length := by
  induction F with
  | nil => simp [Encoding.encodeList]
  | cons row F ih =>
    have hr := Encoding.length_encodeList_lower rawWord row
    rw [Encoding.length_encodeList_cons]
    simp only [List.flatten_cons,List.length_append,List.length_cons,rawRow]
    omega

#print axioms numberedRows_sizes
#print axioms rawBody_counts_le

end GIR.Complexity.OccurrenceProducer
