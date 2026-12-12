import GIR.Complexity.Composition.PolyTLeafRun
import GIR.Complexity.Representation.EncodedSize
import GIR.Complexity.Asymptotics.PolynomialEnvelope

/-! Uniform charge of the actual leaf wrapper. Once the dense body
supplies its resource witness, no extra preparation or multiplicity
resource premise remains. The uniform exponent is in the original n. -/
namespace GIR.Complexity.PolyTLeafRun
open Groundwork GIR.SAT.Occurrence PolyTOccurrenceRun PolyTScheduledWidth
set_option maxHeartbeats 500000

/-- Occurrence-copy input construction has a fixed polynomial size bound,
including every original and copied ambient variable. -/
theorem preparationInput_size : ∃ B : Nat → Nat, PB B ∧ ∀ x : Input, size (preparationInput x) ≤ B (size x) := by
  obtain ⟨B,hB,_,hb⟩ := EncodedSize.poly_size_bound preparationInput_poly
  exact ⟨B,hB,hb⟩

/-- Quantified resource obligation for the only remaining computational
phase, the prepared-data dense body. The premise applies to actual
scheduled prepared outputs, not a hypothetical oracle or preloaded
external data. -/
def TerminalSize (C : Nat) (x : Input) : Prop :=
  let r := reduce x.1.length x.2
  r.n ≤ C*(scheduleScale x.1.length)^4*x.1.length ∧ r.formula.length ≤ 2*r.n+1

def DenseRunBound (D : DenseBody) (C : Nat) : Prop :=
  ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
    ∀ x : Input, validInput x.1.length x.2 = true → TerminalSize C x →
      ∃ U V : Nat, D.Runs (expected x) U V
        (models (reduce x.1.length x.2).n (reduce x.1.length x.2).formula).length ∧
        U ≤ K*(size x+2)^d*2^(H x.1.length) ∧
        V ≤ K*(size x+2)^d*2^(H x.1.length)

/-- The full leaf run, from unreduced terminal CNF, inherits a fixed
polynomial times a sublinear exponential from the dense phase. -/
theorem runs_uniform (D : DenseBody) (C : Nat) (hd : DenseRunBound D C) :
    ∃ K d : Nat, ∃ H : Nat → Nat, SublinearExponent H ∧
      ∀ x : Input, validInput x.1.length x.2 = true → TerminalSize C x →
        ∃ T S : Nat, (machine D).Runs x T S (models x.1.length x.2).length ∧
          T ≤ K*(size x+2)^d*2^(H x.1.length) ∧
          S ≤ K*(size x+2)^d*2^(H x.1.length) := by
  obtain ⟨K,d,H,hH,hp⟩ := PolyTPreparationRun.runs_uniform
  obtain ⟨J,e,G,hG,hq⟩ := hd
  obtain ⟨B,hB,hsize⟩ := preparationInput_size
  let P := fun n : Nat => K*(B n+2)^d
  let Q := fun n : Nat => J*(n+2)^e
  have hP : PB P := (PB.const K).mul ((hB.add (PB.const 2)).pow d)
  have hQ : PB Q := (PB.const J).mul ((PB.id'.add (PB.const 2)).pow e)
  have hA : PB (fun n => P n+Q n+n+2) := (((hP.add hQ).add PB.id').add (PB.const 2))
  obtain ⟨c,hc⟩ := hA
  refine ⟨c,c,fun n => H n+G n,sublinearExponent_add hH hG,?_⟩
  intro x hv hterminal
  obtain ⟨T,S,hprep,hT,hS⟩ := hp (preparationInput x)
  obtain ⟨U,V,hdense,hU,hV⟩ := hq x hv hterminal
  change T ≤ K*(size (preparationInput x)+2)^d*2^(H x.1.length) at hT
  change S ≤ K*(size (preparationInput x)+2)^d*2^(H x.1.length) at hS
  have hp' : K*(size (preparationInput x)+2)^d ≤ P (size x) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hsize x) 2) _)
  have he := sequential_envelope (size x) (P (size x)) (Q (size x))
    (H x.1.length) (G x.1.length) T S U V
    (hT.trans (Nat.mul_le_mul_right _ hp')) (hS.trans (Nat.mul_le_mul_right _ hp')) hU hV
  have hA' : (P (size x)+Q (size x)+size x+2)*2^(H x.1.length+G x.1.length) ≤
      c*(size x+2)^c*2^(H x.1.length+G x.1.length) :=
    Nat.mul_le_mul_right _ ((hc (size x)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  exact ⟨T+1+U,size x+max S V+1,runs_exact D x hv hprep hdense,he.1.trans hA',he.2.trans hA'⟩


#print axioms preparationInput_size
#print axioms runs_uniform
end GIR.Complexity.PolyTLeafRun
