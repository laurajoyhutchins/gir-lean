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

def literalState (v p z : Bool) (src out : List Bool) :
    StructuredProgram.State 3 2 :=
  ⟨counterRegs v p z, counterStacks src out⟩

def parserRegs : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)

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

end GIR.Complexity.OccurrenceProducer
