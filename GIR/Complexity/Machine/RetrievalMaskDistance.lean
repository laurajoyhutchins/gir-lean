import GIR.Complexity.Machine.BinomialInputPreparation
import GIR.RobustRetrieval.Coefficient

/-! Scan a pair of equal-width, preloaded retrieval masks into a unary
directed distance. Both mask cursors are consumed. The cutoff is framed
on stack 15. This module qualifies the nonzero arithmetic branch only;
the caller must still implement the cutoff comparison and zero/sign path. -/
namespace GIR.Complexity.RetrievalMaskDistance
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredProgram GIR.RobustRetrieval
open BinomialCountedLoop (Data frame)
open BinomialMachineStep (state)
set_option maxHeartbeats 400000

def scanState (regs : Fin 8 → Bool) (s t : Mask) (k d : Nat) : Data :=
  ⟨regs,fun i => match i.val with
    | 4 => List.replicate k true
    | 5 => s
    | 6 => t
    | 15 => List.replicate d true
    | _ => []⟩

def ready (regs : Fin 8 → Bool) (s t : Mask) (k d : Nat) : Data :=
  scanState (readRegs regs 0 1 s.head?) s t k d

def peekMask : Cmd 8 16 := .atom (.peek 5 0 1)
def popLeft : Cmd 8 16 := .atom (.pop 5 0 1)
def popRight : Cmd 8 16 := .atom (.pop 6 2 3)
def mark : Cmd 8 16 := .ite 0 (.ite 2 .skip (.atom (.push 4 0))) .skip
def body : Cmd 8 16 := .seq popLeft (.seq popRight (.seq mark peekMask))
def loop : Cmd 8 16 := .while 1 body
def scan : Cmd 8 16 := .seq peekMask loop

theorem peek_eval (regs : Fin 8 → Bool) (s t : Mask) (k d : Nat) :
    Eval peekMask 1 (scanState regs s t k d) (ready regs s t k d) :=
  .atom _ _

theorem flag_cons (regs : Fin 8 → Bool) (a : Bool) (s t : Mask) (k d : Nat) :
    (ready regs (a::s) t k d).regs 1 = true := rfl

theorem flag_nil (regs : Fin 8 → Bool) (t : Mask) (k d : Nat) :
    (ready regs [] t k d).regs 1 = false := rfl

theorem popLeft_eval (regs : Fin 8 → Bool) (a : Bool) (s t : Mask) (k d : Nat) :
    Eval popLeft 1 (ready regs (a::s) t k d)
      (scanState (readRegs (readRegs regs 0 1 (some a)) 0 1 (some a)) s t k d) := by
  have he : (Atom.pop (5 : Fin 16) (0 : Fin 8) 1).eval (ready regs (a::s) t k d) =
      scanState (readRegs (readRegs regs 0 1 (some a)) 0 1 (some a)) s t k d := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .atom _ _

theorem popRight_eval (regs : Fin 8 → Bool) (b : Bool) (s t : Mask) (k d : Nat) :
    Eval popRight 1 (scanState regs s (b::t) k d)
      (scanState (readRegs regs 2 3 (some b)) s t k d) := by
  have he : (Atom.pop (6 : Fin 16) (2 : Fin 8) 3).eval (scanState regs s (b::t) k d) =
      scanState (readRegs regs 2 3 (some b)) s t k d := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .atom _ _

theorem mark_eval (regs : Fin 8 → Bool) (a b : Bool) (s t : Mask) (k d : Nat)
    (ha : regs 0 = a) (hb : regs 2 = b) :
    ∃ u, u ≤ 3 ∧ Eval mark u (scanState regs s t k d)
      (scanState regs s t (k+(if a && !b then 1 else 0)) d) := by
  cases a <;> cases b
  · exact ⟨1,by decide,.ite_false ha (.skip _)⟩
  · exact ⟨1,by decide,.ite_false ha (.skip _)⟩
  · have hp : (Atom.push (4 : Fin 16) (0 : Fin 8)).eval (scanState regs s t k d) =
        scanState regs s t (k+1) d := by
      apply CounterForPrograms.data_ext
      · rfl
      · funext i
        fin_cases i <;> simp [scanState,Atom.eval,Atom.instr,State.ofCfg,execInstr,ha,List.replicate_succ]
    have he : Eval (.atom (.push (4 : Fin 16) (0 : Fin 8))) 1 (scanState regs s t k d)
        (scanState regs s t (k+1) d) := by rw [← hp]; exact .atom _ _
    exact ⟨3,by decide,.ite_true ha (.ite_false hb he)⟩
  · exact ⟨2,by decide,.ite_true ha (.ite_true hb (.skip _))⟩

theorem body_eval (regs : Fin 8 → Bool) (a b : Bool) (s t : Mask) (k d : Nat) :
    ∃ u rf, u ≤ 6 ∧ Eval body u (ready regs (a::s) (b::t) k d)
      (ready rf s t (k+(if a && !b then 1 else 0)) d) := by
  let r := readRegs (readRegs regs 0 1 (some a)) 0 1 (some a)
  let rf := readRegs r 2 3 (some b)
  have ha : rf 0 = a := rfl
  have hb : rf 2 = b := rfl
  obtain ⟨u,hu,hm⟩ := mark_eval rf a b s t k d ha hb
  exact ⟨1+(1+(u+1)),rf,by omega,.seq (popLeft_eval regs a s (b::t) k d)
    (.seq (popRight_eval r b s t k d) (.seq hm (peek_eval rf s t _ d)))⟩

/-- Equal-width cursors suffice: every iteration consumes one pair.
The loop is fixed, and its bound includes all tests and pushes. -/
theorem loop_eval (regs : Fin 8 → Bool) (s t : Mask) (k d : Nat)
    (hl : s.length = t.length) :
    ∃ u rf, u ≤ 7*s.length+1 ∧
      Eval loop u (ready regs s t k d) (ready rf [] [] (k+miss s t) d) := by
  induction s generalizing t regs k with
  | nil =>
    cases t with
    | nil => exact ⟨1,regs,by simp,.while_false (flag_nil regs [] k d)⟩
    | cons b t => simp at hl
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have hlt : s.length = t.length := by simpa using hl
      obtain ⟨u,rs,hu,he⟩ := body_eval regs a b s t k d
      obtain ⟨v,rf,hv,ht⟩ := ih rs t (k+(if a && !b then 1 else 0)) hlt
      have h := Eval.while_true (flag_cons regs a s (b::t) k d) he ht
      have hk : k+(if a && !b then 1 else 0)+miss s t = k+miss (a::s) (b::t) := by
        cases a <;> cases b <;> simp [miss] <;> omega
      rw [hk] at h
      exact ⟨u+v+1,rf,by simp; omega,h⟩

theorem scan_eval (regs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) :
    ∃ u rf, u ≤ 7*s.length+2 ∧
      Eval scan u (scanState regs s t 0 d) (scanState rf [] [] (miss s t) d) := by
  obtain ⟨u,rf,hu,he⟩ := loop_eval regs s t 0 d hl
  rw [Nat.zero_add] at he
  change Eval loop u (ready regs s t 0 d)
    (scanState (readRegs rf 0 1 none) [] [] (miss s t) d) at he
  exact ⟨1+u,readRegs rf 0 1 none,by omega,.seq (peek_eval regs s t 0 d) he⟩

/-- Positive distance can be decremented by consuming one unary token.
The resulting state is exactly the existing arithmetic loader input. -/
def dropOne : Cmd 8 16 := .atom (.pop 4 0 1)

theorem dropOne_eval (regs : Fin 8 → Bool) (n d : Nat) :
    Eval dropOne 1 (scanState regs [] [] (n+1) d)
      (BinomialInputPreparation.rawState (readRegs regs 0 1 (some true)) n d) := by
  have he : (Atom.pop (4 : Fin 16) (0 : Fin 8) 1).eval (scanState regs [] [] (n+1) d) =
      BinomialInputPreparation.rawState (readRegs regs 0 1 (some true)) n d := by
    apply CounterForPrograms.data_ext
    · rfl
    · funext i; fin_cases i <;> rfl
  rw [← he]
  exact .atom _ _

/-- Prepare the arithmetic parameters from actual mask words on the
admitted nonzero branch. Cutoff comparison is not hidden in this code. -/
theorem admitted_eval (regs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (hd : d < miss s t) :
    ∃ u rf, u ≤ 7*s.length+3 ∧
      Eval (.seq scan dropOne) u (scanState regs s t 0 d)
        (BinomialInputPreparation.rawState rf (miss s t-1) d) := by
  obtain ⟨u,rs,hu,he⟩ := scan_eval regs s t d hl
  have hp : miss s t = (miss s t-1)+1 := by omega
  have hdrop := dropOne_eval rs (miss s t-1) d
  rw [← hp] at hdrop
  exact ⟨u+1,_,by omega,.seq he hdrop⟩

#print axioms mark_eval
#print axioms loop_eval
#print axioms scan_eval
#print axioms dropOne_eval
#print axioms admitted_eval
end GIR.Complexity.RetrievalMaskDistance
