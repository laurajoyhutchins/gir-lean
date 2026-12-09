import GIR.Complexity.Machine.SignedClusterHandoff
import GIR.Complexity.Asymptotics.SignedClusterArithmetic

/-! Numeric bridge for the actual signed cluster command. The pair
allowance premise is the existing cubic pair theorem's conclusion,
not an extra operational assumption. Discharge it when merging the
canonical multiplication branch. Archive size is kept distinct from
individual term width. -/
namespace GIR.Complexity.SignedClusterHandoff
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BatchVolumeArithmetic
open SignedAccumulationRuntime (Data view)

def resourceAllowance (M : Nat) : Nat :=
  (8000+11000*31^4)*(M+3)^8

/-- Bind the locally checked scalar inequality to the real allowance
definitions; no cost oracle or replacement arithmetic command. -/
theorem allowance_le (W D B A Q M : Nat)
    (hw : W ≤ 30*(M+1)^2)
    (hl : TermProductPreparation.inputWidth (upperExponent D) W B ≤ 30*(M+1)^2)
    (hq : Q ≤ 30*(M+1)^2)
    (ha : A ≤ 1000*(M+3)^5)
    (ht : MeasuredPairInsertion.allowance (upperExponent D) W B B
        (termPayload W (upperExponent D+1) (B+1))
        (1+(2*(upperExponent D+2)+2)*W) ((D+1)^W) ≤
      10000*(30*(M+1)^2+1)^3) :
    allowance W D B A Q ≤ resourceAllowance M := by
  unfold allowance SignedAccumulationRuntime.allowance
    MeasuredPolynomialAccumulation.allowance MeasuredPolynomialProduct.rowAllowance
    PairReplay.allowance resourceAllowance
  exact (SignedClusterArithmetic.step_arithmetic (30*(M+1)^2) A W
    (TermProductPreparation.inputWidth (upperExponent D) W B) Q _ hw hl hq ht).trans
    (SignedClusterArithmetic.step_polynomial M A ha)

/-- Actual complete accumulation step, with a fixed polynomial
transition allowance. The signed input is already staged on stack 51;
the producer-side handoff and assignment controller are separate. -/
theorem bounded_command_eval (W D B A M : Nat) (z : Int) (old p q : Poly) (d : Data)
    (hd : MeasuredPolynomialProduct.ready old (view d) p)
    (hstage : d.stacks 51 = encode q)
    (hold : (d.stacks 49).length ≤ A) (hnew : (encode q).length ≤ A)
    (hz : z.natAbs = 1) (hs : d.regs 71 = decide (z < 0))
    (hw : d.stacks 52 = List.replicate W true)
    (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = [])
    (h65 : d.regs 65 = false) (h66 : d.regs 66 = true) (h67 : d.regs 67 = false)
    (hp : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B)
    (hw' : W ≤ 30*(M+1)^2)
    (hl : TermProductPreparation.inputWidth (upperExponent D) W B ≤ 30*(M+1)^2)
    (hq' : q.length ≤ 30*(M+1)^2)
    (ha : A ≤ 1000*(M+3)^5)
    (ht : MeasuredPairInsertion.allowance (upperExponent D) W B B
        (termPayload W (upperExponent D+1) (B+1))
        (1+(2*(upperExponent D+2)+2)*W) ((D+1)^W) ≤
      10000*(30*(M+1)^2+1)^3) :
    ∃ n e next, Eval command n d e ∧ n ≤ resourceAllowance M ∧
      MeasuredPolynomialProduct.ready q next (add p (MeasuredPolynomialAccumulation.scaled z q)) ∧
      view e = RecordPrograms.state PairReplay.outer next false true false [] [] ∧
      e.stacks 52 = d.stacks 52 ∧ e.stacks 53 = [] ∧ e.stacks 54 = [] := by
  obtain ⟨n,e,next,he,hb,hn',hv,h52,h53',h54'⟩ :=
    command_eval W D B A z old p q d hd hstage hold hnew hz hs hw h53 h54
      h65 h66 h67 hp hn hq hm
  exact ⟨n,e,next,he,hb.trans (allowance_le W D B A q.length M hw' hl hq' ha ht),
    hn',hv,h52,h53',h54'⟩

/-- In the actual cluster sum, the signs are internal to the product
coefficients. Accepted assignments add the polynomial without applying
a second sign. Rejected assignments are skipped by the controller. -/
theorem scaled_one (q : Poly) : MeasuredPolynomialAccumulation.scaled 1 q = q := by
  induction q with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨e,c⟩
    change (e,1*c) :: MeasuredPolynomialAccumulation.scaled 1 ts = (e,c) :: ts
    rw [Int.one_mul,ih]

#print axioms allowance_le
#print axioms bounded_command_eval
#print axioms scaled_one
end GIR.Complexity.SignedClusterHandoff
