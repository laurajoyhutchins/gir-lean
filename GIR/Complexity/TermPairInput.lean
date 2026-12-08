import GIR.Complexity.TermPairProduct
import GIR.Complexity.TermHeaderMachine

/-! P08: split two physical reversed term records directly into the
disjoint key and coefficient operand ports. Reuse the qualified header
parser; no semantic term decoding occurs in the command. -/
namespace GIR.Complexity.TermPairInput
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open TermPairProduct (Data Code)

def headerRegs (right : Bool) : Fin 16 → Fin 30 :=
  if right then ![0,1,2,3,4,5,6,7,8,9,10,11,25,12,13,14]
  else ![0,1,2,3,4,5,6,7,8,9,10,11,24,12,13,14]

def headerStacks (right : Bool) : Fin 12 → Fin 21 :=
  if right then ![20,0,9,10,14,1,2,3,4,5,6,7]
  else ![20,11,8,10,13,0,1,2,3,4,5,6]

theorem regs_inj (right : Bool) : Function.Injective (headerRegs right) := by
  cases right <;> decide

theorem stacks_inj (right : Bool) : Function.Injective (headerStacks right) := by
  cases right <;> decide

def parse (right : Bool) : Code :=
  liftCommand TermHeaderMachine.command 1 2 (headerRegs right) (headerStacks right)

/-- One lifted parser, with exact physical frame outside the four
active stacks and the four active registers. -/
theorem parse_eval (right : Bool) (w : TermWords) (d : Data)
    (hp : d.stacks (headerStacks right 1) = w.payload.reverse)
    (h2 : d.stacks (headerStacks right 2) = [])
    (h3 : d.stacks (headerStacks right 3) = [])
    (h4 : d.stacks (headerStacks right 4) = []) :
    ∃ e, Eval (parse right) (3*w.payload.length+9*w.magnitude.length+12) d e ∧
      e.regs (headerRegs right 12) = w.negative ∧
      e.stacks (headerStacks right 1) = [] ∧
      e.stacks (headerStacks right 2) = encodeRecords w.coordinates ∧
      e.stacks (headerStacks right 3) = [] ∧
      e.stacks (headerStacks right 4) = w.magnitude ∧
      (∀ i, i ≠ headerStacks right 1 → i ≠ headerStacks right 2 →
        i ≠ headerStacks right 3 → i ≠ headerStacks right 4 →
        e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ headerRegs right 0 → i ≠ headerRegs right 1 →
        i ≠ headerRegs right 2 → i ≠ headerRegs right 12 →
        e.regs i = d.regs i) := by
  let a := projectState (headerRegs right) (headerStacks right) d
  obtain ⟨b,hb,hs,hb1,hb2,hb3,hb4,hframe,hreg⟩ :=
    TermHeaderMachine.command_eval w a hp h2 h3 h4
  let e := embedState (headerRegs right) (headerStacks right) d b
  have he := eval_liftCommand_from_state TermHeaderMachine.command 1 2
    (headerRegs right) (headerStacks right) d (regs_inj right) (stacks_inj right) hb
  have hst (i : Fin 12) : e.stacks (headerStacks right i) = b.stacks i :=
    embedState_stack (headerRegs right) (headerStacks right) d b (stacks_inj right) i
  have hsr (i : Fin 16) : e.regs (headerRegs right i) = b.regs i :=
    embedState_register (headerRegs right) (headerStacks right) d b (regs_inj right) i
  refine ⟨e,by simpa [parse,Nat.add_assoc] using he,
    (hsr 12).trans hs,(hst 1).trans hb1,(hst 2).trans hb2,
    (hst 3).trans hb3,(hst 4).trans hb4,?_,?_⟩
  · intro i h1 h2' h3' h4'
    by_cases hi : ∃ j : Fin 12, headerStacks right j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [hst]
      apply hframe
      · intro h; exact h1 (congrArg (headerStacks right) h)
      · intro h; exact h2' (congrArg (headerStacks right) h)
      · intro h; exact h3' (congrArg (headerStacks right) h)
      · intro h; exact h4' (congrArg (headerStacks right) h)
    · exact embedState_stack_frame (headerRegs right) (headerStacks right) d b i hi
  · intro i h0 h1 h2' h12
    by_cases hi : ∃ j : Fin 16, headerRegs right j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [hsr]
      apply hreg
      · intro h; exact h0 (congrArg (headerRegs right) h)
      · intro h; exact h1 (congrArg (headerRegs right) h)
      · intro h; exact h2' (congrArg (headerRegs right) h)
      · intro h; exact h12 (congrArg (headerRegs right) h)
    · exact embedState_register_frame (headerRegs right) (headerStacks right) d b i hi

def command : Code := .seq (parse false) (parse true)

/-- The input records occupy ports 11 and 0 temporarily; both are
consumed before arithmetic. The accumulator at 12 is preserved.
The four output fields occupy precisely the TermPairProduct inputs. -/
theorem command_eval (left right : TermWords) (d : Data)
    (hl : d.stacks 11 = left.payload.reverse)
    (hr : d.stacks 0 = right.payload.reverse)
    (hclean : ∀ i : Fin 21, i ≠ 0 → i ≠ 11 → i ≠ 12 → d.stacks i = []) :
    ∃ e, Eval command
      (3*(left.payload.length+right.payload.length)+
        9*(left.magnitude.length+right.magnitude.length)+24) d e ∧
      e.stacks 8 = encodeRecords left.coordinates ∧
      e.stacks 9 = encodeRecords right.coordinates ∧
      e.stacks 13 = left.magnitude ∧ e.stacks 14 = right.magnitude ∧
      e.regs 24 = left.negative ∧ e.regs 25 = right.negative ∧
      e.stacks 12 = d.stacks 12 ∧
      (∀ i : Fin 21, i ≠ 8 → i ≠ 9 → i ≠ 12 → i ≠ 13 → i ≠ 14 →
        e.stacks i = []) := by
  obtain ⟨a,ha,has,ha11,ha8,ha10,ha13,haf,har⟩ :=
    parse_eval false left d hl (hclean 8 (by decide) (by decide) (by decide))
      (hclean 10 (by decide) (by decide) (by decide))
      (hclean 13 (by decide) (by decide) (by decide))
  have ha0 : a.stacks 0 = right.payload.reverse :=
    (haf 0 (by decide) (by decide) (by decide) (by decide)).trans hr
  have ha9 : a.stacks 9 = [] :=
    (haf 9 (by decide) (by decide) (by decide) (by decide)).trans
      (hclean 9 (by decide) (by decide) (by decide))
  have ha14 : a.stacks 14 = [] :=
    (haf 14 (by decide) (by decide) (by decide) (by decide)).trans
      (hclean 14 (by decide) (by decide) (by decide))
  obtain ⟨e,he,hes,he0,he9,he10,he14,hef,her⟩ :=
    parse_eval true right a ha0 ha9 ha10 ha14
  refine ⟨e,?_,?_,he9,?_,he14,?_,hes,?_,?_⟩
  · have hcost : (3*left.payload.length+9*left.magnitude.length+12)+
        (3*right.payload.length+9*right.magnitude.length+12) =
        3*(left.payload.length+right.payload.length)+
        9*(left.magnitude.length+right.magnitude.length)+24 := by omega
    rw [← hcost]
    exact ha.seq he
  · exact (hef 8 (by decide) (by decide) (by decide) (by decide)).trans ha8
  · exact (hef 13 (by decide) (by decide) (by decide) (by decide)).trans ha13
  · exact (her 24 (by decide) (by decide) (by decide) (by decide)).trans has
  · exact (hef 12 (by decide) (by decide) (by decide) (by decide)).trans
      (haf 12 (by decide) (by decide) (by decide) (by decide))
  · intro i h8 h9 h12 h13 h14
    by_cases h0 : i = 0
    · subst i; exact he0
    by_cases h10 : i = 10
    · subst i; exact he10
    have he' := hef i h0 h9 h10 h14
    rw [he']
    by_cases h11 : i = 11
    · subst i; exact ha11
    exact (haf i h11 h8 h10 h13).trans (hclean i h0 h11 h12)

#print axioms parse_eval
#print axioms command_eval
end GIR.Complexity.TermPairInput
