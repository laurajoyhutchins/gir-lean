import GIR.Complexity.Machine.SignedAccumulationRuntime

/-! Charged handoff of an actual forward serialized cluster polynomial
from port 51 into the right archive (49). The previous running sum on
port 0 is not moved or reset. Scratch 48 is restored empty. This is
the accumulation-side handoff, not a proof that the producer has yet
installed the next polynomial on port 51. -/
namespace GIR.Complexity.SignedClusterHandoff
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open SignedAccumulationRuntime (Data Code view)
open MeasuredPolynomialFold (encodeTerm)

def encode (p : Poly) : List Bool := encodeRecords (p.map encodeTerm)

def clearOld : Code := .call (StackRoutines.clearProgram 49 68 69)
def transfer (i j : Fin 55) : Code := .call (StackRoutines.transferProgram i j 68 69)
def load : Code := .seq clearOld (.seq (transfer 51 48) (transfer 48 49))
def command : Code := .seq load SignedAccumulationRuntime.command

def cleared (d : Data) : Data :=
  ⟨readRegs d.regs 68 69 none, StackRoutines.clearStacks 49 d.stacks⟩
def moved (i j : Fin 55) (d : Data) : Data :=
  ⟨readRegs d.regs 68 69 none, StackRoutines.transferStacks i j d.stacks⟩

theorem load_eval (d : Data) (h48 : d.stacks 48 = []) :
    ∃ e, Eval load (2*(d.stacks 49).length+3+
        ((3*(d.stacks 51).length+3)+(3*(d.stacks 51).length+3))) d e ∧
      e.stacks 49 = d.stacks 51 ∧ e.stacks 51 = [] ∧
      (∀ i : Fin 55, i ≠ 49 → i ≠ 51 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 72, i ≠ 68 → i ≠ 69 → e.regs i = d.regs i) := by
  let a := cleared d
  let b := moved 51 48 a
  let e := moved 48 49 b
  have ha : Eval clearOld (2*(d.stacks 49).length+3) d a :=
    .call _ (ListRegisterProgram.clear_run 49 68 69 d.regs d.stacks)
  have hb : Eval (transfer 51 48) (3*(a.stacks 51).length+3) a b :=
    .call _ (ListRegisterProgram.transfer_run 51 48 68 69
      (by decide) (by decide) a.regs a.stacks)
  have he : Eval (transfer 48 49) (3*(b.stacks 48).length+3) b e :=
    .call _ (ListRegisterProgram.transfer_run 48 49 68 69
      (by decide) (by decide) b.regs b.stacks)
  have ha51 : a.stacks 51 = d.stacks 51 := by
    simp [a,cleared,StackRoutines.clearStacks]
  have hb48 : b.stacks 48 = (d.stacks 51).reverse := by
    simp [b,moved,a,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks,h48]
  rw [ha51] at hb
  rw [hb48,List.length_reverse] at he
  refine ⟨e,ha.seq (hb.seq he),?_,?_,?_,?_⟩
  · simp [e,b,a,moved,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks,h48]
  · simp [e,b,a,moved,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks]
  · intro i h49 h51
    by_cases hi : i = 48
    · subst i
      simp [e,b,a,moved,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks,h48]
    · simp [e,b,a,moved,cleared,StackRoutines.transferStacks,StackRoutines.clearStacks,h49,h51,hi]
  · intro i h68 h69
    simp [e,b,a,moved,cleared,readRegs,h68,h69]

/-- Changing the right archive leaves every insertion invariant and
every row scratch port unchanged. -/
theorem ready_after_load (old p q : Poly) (d e : Data)
    (hd : MeasuredPolynomialProduct.ready old (view d) p)
    (h49 : e.stacks 49 = encode q)
    (hf : ∀ i : Fin 55, i ≠ 49 → i ≠ 51 → e.stacks i = d.stacks i) :
    MeasuredPolynomialProduct.ready q (view e) p := by
  rcases hd with ⟨hcore,h35,h24,h46,h47,h48,_,h50⟩
  have hc : (PairReplay.view (view e)).stacks = (PairReplay.view (view d)).stacks := by
    funext i
    change e.stacks (SignedAccumulationRuntime.rowStacks (PairReplay.stackMap i)) =
      d.stacks (SignedAccumulationRuntime.rowStacks (PairReplay.stackMap i))
    have hi : (SignedAccumulationRuntime.rowStacks (PairReplay.stackMap i)).val < 46 := i.isLt
    apply hf <;> intro h <;> rw [h] at hi <;> omega
  have hcore' : MeasuredPairInsertion.ready p (PairReplay.view (view e)) := by
    unfold MeasuredPairInsertion.ready at hcore ⊢
    rw [hc]
    exact hcore
  refine ⟨hcore',?_,?_,?_,?_,?_,?_,?_⟩
  · exact (hf 35 (by decide) (by decide)).trans h35
  · exact (hf 24 (by decide) (by decide)).trans h24
  · exact (hf 46 (by decide) (by decide)).trans h46
  · exact (hf 47 (by decide) (by decide)).trans h47
  · exact (hf 48 (by decide) (by decide)).trans h48
  · exact h49
  · exact (hf 50 (by decide) (by decide)).trans h50

def allowance (W D B A Q : Nat) : Nat :=
  8*A+9+SignedAccumulationRuntime.allowance W D B Q

/-- Accumulate a staged cluster polynomial with an actual runtime sign.
The input archive can hold an arbitrary previous polynomial. The old
archive is erased, the next forward word is consumed, and all routing
cost is charged before the signed row runs. -/
theorem command_eval (W D B A : Nat) (z : Int) (old p q : Poly) (d : Data)
    (hd : MeasuredPolynomialProduct.ready old (view d) p)
    (hstage : d.stacks 51 = encode q)
    (hold : (d.stacks 49).length ≤ A) (hnew : (encode q).length ≤ A)
    (hz : z.natAbs = 1) (hs : d.regs 71 = decide (z < 0))
    (hw : d.stacks 52 = List.replicate W true)
    (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = [])
    (h65 : d.regs 65 = false) (h66 : d.regs 66 = true) (h67 : d.regs 67 = false)
    (hp : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B) :
    ∃ n e next, Eval command n d e ∧ n ≤ allowance W D B A q.length ∧
      MeasuredPolynomialProduct.ready q next (add p (MeasuredPolynomialAccumulation.scaled z q)) ∧
      view e = RecordPrograms.state PairReplay.outer next false true false [] [] ∧
      e.stacks 52 = d.stacks 52 ∧ e.stacks 53 = [] ∧ e.stacks 54 = [] := by
  have h48 : d.stacks 48 = [] := hd.2.2.2.2.2.1
  obtain ⟨a,ha,ha49,ha51,hf,hr⟩ := load_eval d h48
  have hready := ready_after_load old p q d a hd (ha49.trans hstage) hf
  have h52' := hf 52 (by decide) (by decide)
  obtain ⟨m,e,next,he,hm',hn',hv,he52,he53,he54⟩ :=
    SignedAccumulationRuntime.command_eval W D B z p q a hready hz
      ((hr 71 (by decide) (by decide)).trans hs)
      (h52'.trans hw)
      ((hf 53 (by decide) (by decide)).trans h53)
      ((hf 54 (by decide) (by decide)).trans h54)
      ((hr 65 (by decide) (by decide)).trans h65)
      ((hr 66 (by decide) (by decide)).trans h66)
      ((hr 67 (by decide) (by decide)).trans h67) hp hn hq hm
  rw [ha51] at hv
  have hlen : (d.stacks 51).length ≤ A := by rw [hstage]; exact hnew
  refine ⟨_,e,next,ha.seq he,?_,hn',hv,he52.trans h52',he53,he54⟩
  unfold allowance
  omega

#print axioms load_eval
#print axioms ready_after_load
#print axioms command_eval
end GIR.Complexity.SignedClusterHandoff
