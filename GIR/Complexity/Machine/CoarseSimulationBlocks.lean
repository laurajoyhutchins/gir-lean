import GIR.Complexity.Machine.CoarseSimulation
import GIR.Complexity.Composition.CoarseStreamEnvelope
import GIR.Complexity.Polynomial.PrefixPolynomialStorage
import GIR.Complexity.Machine.BinomialInputPreparation

/-! First concrete blocks of the coarse simulation. These are the existing
measured binomial command and the independent polynomial storage bound.
Typed consumer execution is certified separately by PolyTScheduledConsumer. -/
namespace GIR.Complexity.CoarseSimulation

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open BatchVolumeArithmetic PrefixPolynomialStorage
open StructuredCalls

/-- Allowance for the remaining measured binomial block. -/
abbrev commonAllowance (X : Nat) : Nat := localAllowance 3000 5 X

/-- The fixed binomial loader/loop is an actual linked call. Its halt is
included in the trace and becomes the return jump under compilation. -/
theorem binomial_block (regs : Fin 8 → Bool) (n d X : Nat)
    (hd : d ≤ n) (hX : n+2 ≤ X) :
    ∃ t e, MacroCmd.Run (commonAllowance X)
      (.block (.call BinomialInputPreparation.program)) 1 t
        (BinomialInputPreparation.rawState regs n d) e ∧
      BinaryArithmetic.toNat (e.stacks 0) = (statsRun n d).1 ∧
      BinaryArithmetic.toNat (e.stacks 2) = (statsRun n d).2 ∧
      e.stacks 15 = [] := by
  obtain ⟨t,e,ht,htrace,hcoef,hsum,hclear⟩ :=
    BinomialInputPreparation.program_eval regs n d hd
  have h3 : t ≤ 2400*(n+2)^3 :=
    ht.trans (BinomialInputPreparation.totalBound_cubic n d hd)
  have hx : 0 < X := by omega
  have hp : (n+2)^3 ≤ X^5 :=
    (Nat.pow_le_pow_left hX 3).trans (Nat.pow_le_pow_right hx (by decide))
  have h := Nat.mul_le_mul (show 2400 ≤ 3000 by decide) hp
  refine ⟨t,e,.block (.call _ htrace) ?_,hcoef,hsum,hclear⟩
  change t ≤ 3000*X^5+1
  omega

/-- The outer framing of a retained list of canonical polynomials is
no larger than the existing batch volume majorant. This charges all
simultaneously retained polynomials, not just the final signed sum.
Actual machine scratch and encoding generation are separate. -/
theorem live_polynomials_le (u D B R M : Nat) (ps : List Poly)
    (hR : ps.length ≤ R)
    (h : ∀ p ∈ ps, KeysWithin (BoundedKey u D) p ∧
      (keys p).Nodup ∧ coefficientMass p ≤ 2^B)
    (hu : u ≤ M) (hD : upperExponent D+1 ≤ M) (hB : B+1 ≤ M)
    (hS : (D+1)^u ≤ M) (hRM : R ≤ M) :
    (encodedPolys ps).length ≤ 1000*(M+1)^5 := by
  let H := upperExponent D+1
  let L := B+1
  let S := (D+1)^u
  let Q := (2*termPayload u H L+2)*S
  have h0 := encodedPolys_length_le u D B R ps hR h
  change (encodedPolys ps).length ≤ 1+(2*(1+Q)+2)*R at h0
  have hbatch : 1+Q ≤ batchPayload u H L S := by
    change 1+Q ≤ 2*u+2+Q
    omega
  have hprod := Nat.mul_le_mul_right R (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hbatch) 2)
  have hstream : 1+(2*(1+Q)+2)*R ≤ streamBits u H L S R :=
    Nat.add_le_add_left hprod 1
  exact h0.trans (hstream.trans (CoarseStreamEnvelope.volume_le u H L S R M hu hD hB hS hRM))

#print axioms binomial_block
#print axioms live_polynomials_le
end GIR.Complexity.CoarseSimulation
