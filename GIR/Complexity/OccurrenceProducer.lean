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
theorem literal_trace {n : Nat} (l : SAT.Literal (Fin n))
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
theorem readLiteral_eval {n : Nat} (l : SAT.Literal (Fin n))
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
theorem readNumberedLiteral_eval {n : Nat} (l : SAT.Literal (Fin n))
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

end GIR.Complexity.OccurrenceProducer
