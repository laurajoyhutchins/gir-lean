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
      simp only [Encoding.encodeNat, List.replicate_add, List.append_assoc]
      rfl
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
end GIR.Complexity.OccurrenceProducer
