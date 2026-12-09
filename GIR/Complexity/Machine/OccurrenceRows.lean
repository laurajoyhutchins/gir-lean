import GIR.Complexity.Machine.OccurrencePortFrames
import GIR.Complexity.Machine.OccurrenceRowEmission

namespace GIR.Complexity.OccurrenceProducer
open OAI.Algorithms.SubexponentialSAT
open BitProgram CounterPrograms StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState)

private theorem projectOriginal (src original marks row orig : List Bool) (v p z : Bool) :
    projectState id originalEmitStack (rowState v p z src original marks [] [] row orig) =
      filterState v p z original marks orig [] := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

private theorem embedOriginal (src original marks row orig : List Bool) (v p z : Bool) :
    embedState id originalEmitStack (rowState v p z src original marks [] [] row orig)
      (filterState true false z [] marks (true::(Encoding.frame original++orig)) []) =
      rowState true false z src [] marks [] [] row (true::(Encoding.frame original++orig)) := by
  unfold embedState
  rw [ProgramLinking.extend_id]
  apply congrArg₂ StructuredProgram.State.mk
  · rfl
  · have hs : (filterState true false z [] marks (true::(Encoding.frame original++orig)) []).stacks =
        (![[],marks,true::(Encoding.frame original++orig),[]] : Fin 4 → List Bool) := by
      funext i
      fin_cases i <;> rfl
    rw [hs]
    change Function.extend OccurrencePortFrames.originalPorts _
      (![src,original,marks,[],[],row,orig] : Fin 7 → List Bool) = _
    exact OccurrencePortFrames.extendOriginal src original marks ([] : List Bool) row orig
      (true::(Encoding.frame original++orig)) []

private theorem emitOriginalAt_eval (src original marks row orig : List Bool)
    (v p z : Bool) :
    Eval emitOriginalAt (3*original.length+3+(5*original.length+7)+1)
      (rowState v p z src original marks [] [] row orig)
      (rowState true false z src [] marks [] [] row
        (true::(Encoding.frame original++orig))) := by
  have hlocal : Eval emitWord (3*original.length+3+(5*original.length+7))
      (projectState id originalEmitStack (rowState v p z src original marks [] [] row orig))
      (filterState true false z [] marks (true::(Encoding.frame original++orig)) []) := by
    rw [projectOriginal]
    exact emitWord_eval original marks orig v p z
  have he := eval_liftCommand_from_state emitWord 0 2 id originalEmitStack
    (rowState v p z src original marks [] [] row orig)
    Function.injective_id originalEmitStack.injective hlocal
  rw [embedOriginal] at he
  exact he

def numberedWord (i : Nat) (sign : Bool) : List Bool :=
  Encoding.encodeNat (2*i+if sign then 1 else 0)
def originalWord {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) : List Bool :=
  Encoding.encodeNat l.variable.val
def rawWord {n : Nat} (l : OAI.Algorithms.SubexponentialSAT.SAT.Literal (Fin n)) : List Bool :=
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

end GIR.Complexity.OccurrenceProducer
