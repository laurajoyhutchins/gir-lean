import GIR.Complexity.Machine.CoarseSimulation
import GIR.Complexity.Composition.CoarseStreamEnvelope
import GIR.Complexity.Polynomial.PrefixPolynomialStorage
import GIR.Complexity.Machine.ScheduledCountOutput
import GIR.Complexity.Machine.BinomialInputPreparation

/-! First concrete blocks of the coarse simulation. These are the existing
measured commands, with their exact output statements unchanged. The
stream block begins with a preloaded stream; it does not generate that
stream. The binomial block begins with actual unary parameter words. -/
namespace GIR.Complexity.CoarseSimulation

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open GIR.Counting GIR.Algebra GIR.Scheme GIR.Geography GIR.RobustRetrieval
open BatchVolumeArithmetic PrefixPolynomialStorage
open StructuredCalls

/-- Use a single allowance for both of the currently admitted blocks.
Further blocks can enlarge the fixed degree or coefficient. -/
abbrev commonAllowance (X : Nat) : Nat := localAllowance 3000 5 X

/-- The already measured geographic consumer needs no new cost proof.
Its actual input, time and prefix-space envelope is bounded by a fifth
power of the six resource dimensions. The output count is exact. -/
theorem consumer_block (a b g N X : Nat) (f : GIR.CNF.Formula)
    (ha : 0 < a) (hab : 2*a < b) (hg : 2 ≤ g)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (hX : CoarseStreamEnvelope.common a b g N f+1 ≤ X) :
    ∃ t e, MacroCmd.Run (commonAllowance X) (.block ScheduledCountOutput.command)
      1 t (ScheduledStreamInput.initial a b g N f) e ∧
      e.stacks 4 = binaryNat (GIR.CNF.modelCount N f) := by
  obtain ⟨t,e,he,ht,hout⟩ := ScheduledCountOutput.command_eval a b g N f ha hab hg hv
  have h := CoarseStreamEnvelope.scheduled_preloaded_le a b g N f
  have ht' : t ≤ 3000*(CoarseStreamEnvelope.common a b g N f+1)^5 := by omega
  have hb := ht'.trans (Nat.mul_le_mul_left 3000 (Nat.pow_le_pow_left hX 5))
  refine ⟨t,e,.block he ?_,hout⟩
  change t ≤ 3000*X^5+1
  omega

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

#print axioms consumer_block
#print axioms binomial_block
#print axioms live_polynomials_le
end GIR.Complexity.CoarseSimulation
