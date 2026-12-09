import GIR.Complexity.Machine.ProducerClusterReplay
import GIR.Counting.LocalAssignments

/-! Expand a copied reverse cluster membership word and a copied reverse
assignment path to a dense Boolean word in variable-ID order. A false
membership consumes no assignment bit. Every true membership consumes
one bit, including false assignment bits. Both source archives remain
available to the enclosing controller via the separately charged copies. -/
namespace GIR.Complexity.ProducerAssignmentWord
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram
open ProducerControl

abbrev Data := State 4 3
abbrev Code := Cmd 4 3

def state (r : Fin 4 → Bool) (members bits out : List Bool) : Data :=
  ⟨r,![members,bits,out]⟩

def atom (a : StructuredProgram.Atom 4 3) : Code := .base (.atom a)
def readMember : Code := atom (.pop 0 0 1)
def selectBit : Code := .ite 0 (atom (.pop 1 2 3)) (atom (.set 2 false))
def body : Code := .seq selectBit (.seq (atom (.push 2 2)) readMember)
def loop : Code := .while 1 body
def command : Code := .seq readMember loop

/-- The proof-side streaming expansion exactly mirrors the stack order.
No executable call to this function is used. -/
def expand : List Bool → List Bool → List Bool → List Bool
  | [], _, out => out
  | false::ms, bs, out => expand ms bs (false::out)
  | true::ms, b::bs, out => expand ms bs (b::out)
  | true::ms, [], out => expand ms [] (false::out)

def ready (r : Fin 4 → Bool) (members bits out : List Bool) : Data :=
  state (readRegs r 0 1 members.head?) members.tail bits out

theorem readMember_eval (r : Fin 4 → Bool) (members bits out : List Bool) :
    Eval readMember 1 (state r members bits out) (ready r members bits out) := by
  have he : (StructuredProgram.Atom.pop (0 : Fin 3) (0 : Fin 4) 1).eval (state r members bits out) =
      ready r members bits out := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .base (.atom _ _)

theorem falseBody_eval (r : Fin 4 → Bool) (ms bs out : List Bool) :
    ∃ q, Eval body 4 (ready r (false::ms) bs out) (ready q ms bs (false::out)) := by
  let d := ready r (false::ms) bs out
  let a := (StructuredProgram.Atom.set (s:=3) (2 : Fin 4) false).eval d
  let b := (StructuredProgram.Atom.push (2 : Fin 3) (2 : Fin 4)).eval a
  have hb : b = state b.regs ms bs (false::out) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have ha : Eval selectBit 2 d a := .ite_false (by rfl) (.base (.atom _ _))
  have hp : Eval (atom (.push 2 2)) 1 a b := .base (.atom _ _)
  have hr : Eval readMember 1 b (ready b.regs ms bs (false::out)) := by
    rw [hb]; exact readMember_eval _ _ _ _
  exact ⟨b.regs,ha.seq (hp.seq hr)⟩

theorem trueBody_eval (r : Fin 4 → Bool) (ms bs out : List Bool) (v : Bool) :
    ∃ q, Eval body 4 (ready r (true::ms) (v::bs) out) (ready q ms bs (v::out)) := by
  let d := ready r (true::ms) (v::bs) out
  let a := (StructuredProgram.Atom.pop (1 : Fin 3) (2 : Fin 4) 3).eval d
  let b := (StructuredProgram.Atom.push (2 : Fin 3) (2 : Fin 4)).eval a
  have hb : b = state b.regs ms bs (v::out) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> rfl
  have ha : Eval selectBit 2 d a := .ite_true (by rfl) (.base (.atom _ _))
  have hp : Eval (atom (.push 2 2)) 1 a b := .base (.atom _ _)
  have hr : Eval readMember 1 b (ready b.regs ms bs (v::out)) := by
    rw [hb]; exact readMember_eval _ _ _ _
  exact ⟨b.regs,ha.seq (hp.seq hr)⟩

theorem loop_eval (r : Fin 4 → Bool) (members bits out : List Bool)
    (h : bits.length = members.countP id) :
    ∃ q, Eval loop (5*members.length+1) (ready r members bits out)
      (ready q [] [] (expand members bits out)) := by
  induction members generalizing r bits out with
  | nil =>
    have hz : bits = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst bits
    exact ⟨r,.while_false (by rfl)⟩
  | cons v ms ih =>
    cases v with
    | false =>
      have hl : bits.length = ms.countP id := by simpa using h
      obtain ⟨q,hb⟩ := falseBody_eval r ms bits out
      obtain ⟨z,he⟩ := ih q bits (false::out) hl
      refine ⟨z,?_⟩
      have he' := Eval.while_true (by rfl : (ready r (false::ms) bits out).regs 1 = true) hb he
      rw [show 5*(false::ms).length+1 = 4+(5*ms.length+1)+1 by simp; omega]
      exact he'
    | true =>
      cases bits with
      | nil => simp at h
      | cons v bs =>
        have hl : bs.length = ms.countP id := by simp at h; omega
        obtain ⟨q,hb⟩ := trueBody_eval r ms bs out v
        obtain ⟨z,he⟩ := ih q bs (v::out) hl
        refine ⟨z,?_⟩
        have he' := Eval.while_true (by rfl : (ready r (true::ms) (v::bs) out).regs 1 = true) hb he
        rw [show 5*(true::ms).length+1 = 4+(5*ms.length+1)+1 by simp; omega]
        exact he'

theorem command_eval (r : Fin 4 → Bool) (members bits : List Bool)
    (h : bits.length = members.countP id) :
    ∃ q, Eval command (5*members.length+2) (state r members bits [])
      (ready q [] [] (expand members bits [])) := by
  obtain ⟨q,he⟩ := loop_eval r members bits [] h
  refine ⟨q,?_⟩
  rw [show 5*members.length+2 = 1+(5*members.length+1) by omega]
  exact (readMember_eval r members bits []).seq he

/-- A forward dense assignment specification, zero outside the cluster. -/
def dense : List Bool → List Bool → List Bool
  | [], _ => []
  | false::ms, bs => false :: dense ms bs
  | true::ms, b::bs => b :: dense ms bs
  | true::ms, [] => false :: dense ms []

theorem expand_eq (ms bs out : List Bool) :
    expand ms bs out = (dense ms bs).reverse ++ out := by
  induction ms generalizing bs out with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> cases bs <;> simp [expand,dense,ih,List.reverse_cons,List.append_assoc]

theorem dense_length (ms bs : List Bool) : (dense ms bs).length = ms.length := by
  induction ms generalizing bs with
  | nil => rfl
  | cons m ms ih => cases m <;> cases bs <;> simp [dense,ih]

theorem dense_append (ms ns bs cs : List Bool) (h : bs.length = ms.countP id) :
    dense (ms++ns) (bs++cs) = dense ms bs ++ dense ns cs := by
  induction ms generalizing bs with
  | nil =>
    have hz : bs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst bs; rfl
  | cons m ms ih =>
    cases m with
    | false => simp [dense,ih bs (by simpa using h)]
    | true =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        have hh : bs.length = ms.countP id := by simp at h; omega
        simp [dense,ih bs hh]

theorem dense_reverse (ms bs : List Bool) (h : bs.length = ms.countP id) :
    dense ms.reverse bs.reverse = (dense ms bs).reverse := by
  induction ms generalizing bs with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | false =>
      have hh : bs.length = ms.countP id := by simpa using h
      have hrev : bs.reverse.length = ms.reverse.countP id := by simpa using hh
      rw [List.reverse_cons,← List.append_nil bs.reverse,
        dense_append _ _ _ _ hrev]
      simp [dense,ih bs hh,List.reverse_cons]
    | true =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        have hh : bs.length = ms.countP id := by simp at h; omega
        have hrev : bs.reverse.length = ms.reverse.countP id := by simpa using hh
        rw [List.reverse_cons,List.reverse_cons,dense_append _ _ _ _ hrev]
        simp [dense,ih bs hh,List.reverse_cons]

theorem expand_reversed (ms bs : List Bool) (h : bs.length = ms.countP id) :
    expand ms.reverse bs.reverse [] = dense ms bs := by
  rw [expand_eq,dense_reverse _ _ h,List.reverse_reverse,List.append_nil]

/-- Physical input consists of the actual reverse membership archive
and actual reverse assignment path. Output is in increasing variable
index order and can be consumed by arithmetic and hint lookup. -/
theorem reversed_command_eval (r : Fin 4 → Bool) (ms bs : List Bool)
    (h : bs.length = ms.countP id) :
    ∃ q, Eval command (5*ms.length+2)
      (state r ms.reverse bs.reverse []) (ready q [] [] (dense ms bs)) := by
  have hr : bs.reverse.length = ms.reverse.countP id := by simpa using h
  obtain ⟨q,he⟩ := command_eval r ms.reverse bs.reverse hr
  rw [List.length_reverse,expand_reversed ms bs h] at he
  exact ⟨q,he⟩

#print axioms command_eval
#print axioms expand_reversed
#print axioms reversed_command_eval
end GIR.Complexity.ProducerAssignmentWord
