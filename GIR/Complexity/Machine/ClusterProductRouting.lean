import GIR.Complexity.Machine.SignedClusterBudget
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram

/-! Fixed disjoint allocation for the 71-register/53-stack factor fold
and 72-register/55-stack signed cluster accumulator. A forward product
word moves from producer output 0 to accumulator staging port 51 by
two actual transfers. Both call return charges and scratch are explicit.
The producer itself is a fixed command parameter; its concrete Eval
witness must be supplied (e.g. FactorListFold.scheduled_inner_eval).
No arbitrary polynomial injection occurs between calls. -/
namespace GIR.Complexity.ClusterProductRouting
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls

abbrev Data := StructuredProgram.State 145 109
abbrev Code := Cmd 145 109

def accRegs : Fin 72 → Fin 145 := Fin.castAdd 73
def accStacks : Fin 55 → Fin 109 := Fin.castAdd 54
def prodRegs (i : Fin 71) : Fin 145 := ⟨72+i.val, by omega⟩
def prodStacks (i : Fin 53) : Fin 109 := ⟨55+i.val, by omega⟩
theorem accRegs_inj : Function.Injective accRegs := Fin.castAdd_injective 72 73
theorem accStacks_inj : Function.Injective accStacks := Fin.castAdd_injective 55 54
theorem prodRegs_inj : Function.Injective prodRegs := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 72+i.val = 72+j.val at hh
  omega
theorem prodStacks_inj : Function.Injective prodStacks := by
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 55+i.val = 55+j.val at hh
  omega

def accView (d : Data) : SignedAccumulationRuntime.Data := projectState accRegs accStacks d
def prodView (d : Data) : StructuredProgram.State 71 53 := projectState prodRegs prodStacks d

def transfer (i j : Fin 109) : Code := .call (StackRoutines.transferProgram i j 143 144)
def moved (i j : Fin 109) (d : Data) : Data :=
  ⟨readRegs d.regs 143 144 none, StackRoutines.transferStacks i j d.stacks⟩
def route : Code := .seq (transfer 55 108) (transfer 108 51)

theorem route_eval (d : Data) (h51 : d.stacks 51 = []) (h108 : d.stacks 108 = []) :
    ∃ e, Eval route (6*(d.stacks 55).length+6) d e ∧
      e.stacks 51 = d.stacks 55 ∧ e.stacks 55 = [] ∧ e.stacks 108 = [] ∧
      (∀ i : Fin 109, i ≠ 51 → i ≠ 55 → i ≠ 108 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 145, i ≠ 143 → i ≠ 144 → e.regs i = d.regs i) := by
  let a := moved 55 108 d
  let e := moved 108 51 a
  have ha : Eval (transfer 55 108) (3*(d.stacks 55).length+3) d a :=
    .call _ (ListRegisterProgram.transfer_run 55 108 143 144
      (by decide) (by decide) d.regs d.stacks)
  have he : Eval (transfer 108 51) (3*(a.stacks 108).length+3) a e :=
    .call _ (ListRegisterProgram.transfer_run 108 51 143 144
      (by decide) (by decide) a.regs a.stacks)
  have ha108 : a.stacks 108 = (d.stacks 55).reverse := by
    change StackRoutines.transferStacks 55 108 d.stacks 108 = _
    rw [StackRoutines.transferStacks_dst,h108,List.append_nil]
  have ha51 : a.stacks 51 = [] :=
    (StackRoutines.transferStacks_frame 55 108 51 d.stacks (by decide) (by decide)).trans h51
  rw [ha108,List.length_reverse] at he
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · rw [show 6*(d.stacks 55).length+6 =
        (3*(d.stacks 55).length+3)+(3*(d.stacks 55).length+3) by omega]
    exact ha.seq he
  · change StackRoutines.transferStacks 108 51 a.stacks 51 = _
    rw [StackRoutines.transferStacks_dst,ha108,ha51,List.append_nil,List.reverse_reverse]
  · change StackRoutines.transferStacks 108 51 a.stacks 55 = []
    rw [StackRoutines.transferStacks_frame 108 51 55 a.stacks (by decide) (by decide)]
    exact StackRoutines.transferStacks_src 55 108 d.stacks (by decide)
  · exact StackRoutines.transferStacks_src 108 51 a.stacks (by decide)
  · intro i h51' h55 h108'
    change StackRoutines.transferStacks 108 51 a.stacks i = _
    rw [StackRoutines.transferStacks_frame 108 51 i a.stacks h108' h51']
    exact StackRoutines.transferStacks_frame 55 108 i d.stacks h55 h108'
  · intro i h143 h144
    change readRegs a.regs 143 144 none i = _
    rw [StackRoutines.readRegs_frame a.regs 143 144 i none h143 h144]
    exact StackRoutines.readRegs_frame d.regs 143 144 i none h143 h144

def produceAndRoute (producer : Cmd 71 53) : Code :=
  .seq (liftCommand producer 52 0 prodRegs prodStacks) route

def staged (d : SignedAccumulationRuntime.Data) (q : Poly) :
    SignedAccumulationRuntime.Data :=
  { d with stacks := Function.update d.stacks 51 (SignedClusterHandoff.encode q) }

/-- Exact physical producer-to-accumulator handoff. The producer output
is consumed, both scratch stacks are empty, and all accumulator ports
other than the staged word retain their previous state. -/
theorem produceAndRoute_eval (producer : Cmd 71 53) (d : Data)
    (q : Poly) (t : Nat) (out : StructuredProgram.State 71 53)
    (hp : Eval producer t (prodView d) out)
    (hout : out.stacks 0 = SignedClusterHandoff.encode q)
    (h51 : d.stacks 51 = []) (h108 : d.stacks 108 = []) :
    ∃ e, Eval (produceAndRoute producer)
      (t+1+(6*(SignedClusterHandoff.encode q).length+6)) d e ∧
      accView e = staged (accView d) q ∧ e.stacks 55 = [] ∧ e.stacks 108 = [] := by
  let a := embedState prodRegs prodStacks d out
  have ha := eval_liftCommand_from_state producer 52 0 prodRegs prodStacks d
    prodRegs_inj prodStacks_inj hp
  have hs (i : Fin 109) (hi : i.val < 55 ∨ 108 ≤ i.val) : a.stacks i = d.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hh := congrArg Fin.val hj
    change 55+j.val = i.val at hh
    have hj' := j.isLt
    omega
  have hr (i : Fin 145) (hi : i.val < 72) : a.regs i = d.regs i := by
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hh := congrArg Fin.val hj
    change 72+j.val = i.val at hh
    omega
  have ha55 : a.stacks 55 = SignedClusterHandoff.encode q :=
    (embedState_stack prodRegs prodStacks d out prodStacks_inj 0).trans hout
  obtain ⟨e,he,hstage,h55,hscratch,hframe,hregs⟩ := route_eval a
    ((hs 51 (Or.inl (by decide))).trans h51)
    ((hs 108 (Or.inr (by decide))).trans h108)
  rw [ha55] at he hstage
  refine ⟨e,ha.seq he,?_,h55,hscratch⟩
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    change e.regs (accRegs i) = d.regs (accRegs i)
    have hi : (accRegs i).val < 72 := i.isLt
    rw [hregs (accRegs i) (by intro h; rw [h] at hi; omega)
      (by intro h; rw [h] at hi; omega)]
    exact hr _ hi
  · funext i
    change e.stacks (accStacks i) =
      Function.update (accView d).stacks 51 (SignedClusterHandoff.encode q) i
    by_cases hi : i = 51
    · subst i
      rw [Function.update_self]
      exact hstage
    · have hv : (accStacks i).val < 55 := i.isLt
      have hn : accStacks i ≠ 51 := by
        intro h
        apply hi
        exact Fin.ext (congrArg Fin.val h)
      rw [Function.update_of_ne hi, hframe _ hn
        (by intro h; rw [h] at hv; omega)
        (by intro h; rw [h] at hv; omega)]
      exact hs _ (Or.inl hv)

#print axioms route_eval
#print axioms produceAndRoute_eval
end GIR.Complexity.ClusterProductRouting
