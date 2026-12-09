import GIR.Complexity.Machine.InsertionResources
import GIR.Complexity.Machine.TermProductPreparation
import GIR.Complexity.Machine.MeasuredPolynomialFold

/-! The actual pair callback, prior to preserving replay of the left
operand. Product preparation and insertion use disjoint physical
workspaces, joined by the exact key, magnitude and sign ports. -/
namespace GIR.Complexity.MeasuredPairInsertion
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open TermProductRouting (Data Code)
open InsertionRecordIterator (records)

def regs : Fin 32 → Fin 62 := Fin.castAdd 30
def stackMap : Fin 24 → Fin 46 := Fin.castAdd 22
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 32 30
theorem stacks_inj : Function.Injective stackMap := Fin.castAdd_injective 24 22
def view (d : Data) := projectState regs stackMap d
def insert : Code := liftCommand MeasuredInsertion.command 0 0 regs stackMap
def command : Code := .seq TermProductPreparation.command insert

def ready (p : Poly) (d : Data) : Prop :=
  d.stacks 0 = encodeRecords (records p) ∧ d.stacks 10 = [false] ∧
  (∀ i : Fin 46, i.val < 24 → i ≠ 0 → i ≠ 10 → d.stacks i = []) ∧
  d.stacks 36 = [false] ∧
  (∀ i : Fin 46, 24 ≤ i.val → i ≠ 24 → i ≠ 35 → i ≠ 36 → d.stacks i = [])

def allowance (H W C D L K N : Nat) :=
  TermProductPreparation.uniformBudget H W C +
  InsertionResources.timeAllowance (D+1) L K N + 1

theorem command_eval (H W C D L K N : Nat) (xs ys : List Nat) (c v : Int)
    (p : Poly) (d : Data)
    (hd : ready p d)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (hc : c.natAbs ≤ 2^C) (hv : v.natAbs ≤ 2^C)
    (hz : (c*v).natAbs ≤ 2^D)
    (hp : ∀ t ∈ p, t.2.natAbs ≤ 2^D)
    (hL : ∀ t ∈ p, (termWords binaryNat t).payload.length ≤ L)
    (hk : (InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).length ≤ K)
    (hN : p.length ≤ N) :
    ∃ t e, Eval command t d e ∧ t ≤ allowance H W C D L K N ∧
      ready (insertTerm (List.zipWith (·+·) xs ys) (c*v) p) e ∧
      e.stacks 24 = [] ∧ e.stacks 35 = [] := by
  rcases hd with ⟨h0,h10,hlo,h36,hhi⟩
  obtain ⟨n,a,ha,hn,ha7,ha12,ha24,ha36,hac,haf⟩ :=
    TermProductPreparation.bounded_command_eval H W xs ys c v hlen hw hx hy d
      hl hr h36 hhi (hlo 7 (by decide) (by decide) (by decide))
      (hlo 12 (by decide) (by decide) (by decide))
  let key := List.zipWith (·+·) xs ys
  let z := c*v
  have hready : MeasuredInsertion.ready key z p (view a) := by
    refine ⟨(haf 0 (by decide) (by decide) (by decide)).trans h0,
      ha7,ha12,ha24,(haf 10 (by decide) (by decide) (by decide)).trans h10,?_⟩
    intro i hi0 hi7 hi10 hi12
    have hval : (stackMap i).val < 24 := i.isLt
    have hne (j : Fin 24) (hj : i ≠ j) : stackMap i ≠ stackMap j :=
      fun h => hj (stacks_inj h)
    exact (haf (stackMap i) hval (hne 7 hi7) (hne 12 hi12)).trans
      (hlo (stackMap i) hval (hne 0 hi0) (hne 10 hi10))
  obtain ⟨m,b,hb,hm,hb0,hb10,hbc⟩ :=
    InsertionResources.bounded_command_eval key z D L K N p (view a) hready hz hp hL hk hN
  let e := embedState regs stackMap a b
  have he := eval_liftCommand_from_state MeasuredInsertion.command 0 0
    regs stackMap a regs_inj stacks_inj hb
  have hst (i : Fin 24) : e.stacks (stackMap i) = b.stacks i :=
    embedState_stack regs stackMap a b stacks_inj i
  have hframe (i : Fin 46) (hi : 24 ≤ i.val) : e.stacks i = a.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have h := congrArg Fin.val hj
    change j.val = i.val at h
    omega
  have hprep := TermProductPreparation.preparationBudget_le H W C xs ys c v hlen hw hx hy hc hv
  refine ⟨n+(m+1),e,ha.seq he,?_,?_,?_,?_⟩
  · unfold allowance
    omega
  · refine ⟨(hst 0).trans hb0,(hst 10).trans hb10,?_,
      (hframe 36 (by decide)).trans ha36,?_⟩
    · intro i hi h0' h10'
      let j : Fin 24 := ⟨i.val,hi⟩
      have hj : stackMap j = i := Fin.ext rfl
      have j0 : j ≠ 0 := by intro h; apply h0'; rw [← hj,h]; rfl
      have j10 : j ≠ 10 := by intro h; apply h10'; rw [← hj,h]; rfl
      rw [← hj,hst]
      exact hbc j j0 j10
    · intro i hi _ _ h36'
      exact (hframe i hi).trans (hac i hi h36')
  · exact (hframe 24 (by decide)).trans (hac 24 (by decide) (by decide))
  · exact (hframe 35 (by decide)).trans (hac 35 (by decide) (by decide))

#print axioms command_eval
end GIR.Complexity.MeasuredPairInsertion
