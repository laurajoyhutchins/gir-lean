import GIR.Complexity.Polynomial.PrefixPolynomialStorage
import GIR.Complexity.Machine.OrderedInnerContract

/-! Bridge the qualified prefix mass and support lemmas to the numeric
hypotheses of the actual ordered pair callback. Bounds are measured
against the complete input mass, not the possibly cancelled output. -/
namespace GIR.Complexity.PrefixAdmission
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProgramEncoding BatchVolume BatchVolumeArithmetic
open MeasuredPolynomialFold (Term encodeTerm pairStep)
open PrefixPolynomialStorage (rowPrefix rowPrefix_mass rowPrefix_support)

theorem accumulator_bounds (u D B : Nat) (a : Poly)
    (hk : KeysWithin (BoundedKey u D) a) (hn : (keys a).Nodup)
    (hm : coefficientMass a ≤ 2^B) :
    (∀ x ∈ a, x.2.natAbs ≤ 2^B) ∧
    (∀ x ∈ a, (encodeTerm x).length ≤
      termPayload u (upperExponent D+1) (B+1)) ∧
    a.length ≤ (D+1)^u := by
  refine ⟨?_,?_,bounded_support_length_le u D a hn hk⟩
  · intro x hx
    exact (storedCoefficient_le_mass a x.1 x.2 hx).trans hm
  · intro x hx
    rcases x with ⟨e,c⟩
    have he := hk e (List.mem_map.mpr ⟨(e,c),hx,rfl⟩)
    have hc := (storedCoefficient_le_mass a e c hx).trans hm
    apply term_length_le
    refine ⟨binaryNat_length_le hc,?_,?_⟩
    · simpa [termWords] using Nat.le_of_eq he.1
    · intro coord hcoord
      change coord ∈ e.map binaryNat at hcoord
      obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hcoord
      exact binaryNat_length_le ((he.2 x hx').trans (le_two_pow_upperExponent D))

theorem ordered_prefix_bounds (u D E B : Nat) (done rest : Poly)
    (t : Term) (q : Poly)
    (hp : KeysWithin (BoundedKey u D) (done++t::rest))
    (hq : KeysWithin (BoundedKey u E) q)
    (hm : coefficientMass (done++t::rest)*coefficientMass q ≤ 2^B)
    (pre : Poly) (v : Term) (tail : Poly) (hs : q = pre++v::tail) :
    let a := pre.foldl (pairStep t) (mul done q)
    (∀ x ∈ a, x.2.natAbs ≤ 2^B) ∧
    (∀ x ∈ a, (encodeTerm x).length ≤
      termPayload u (upperExponent (D+E)+1) (B+1)) ∧
    a.length ≤ (D+E+1)^u := by
  rcases t with ⟨e,c⟩
  have ht : q.take pre.length = pre := by
    rw [hs]
    simp
  have ha : rowPrefix done e c q pre.length =
      pre.foldl (pairStep (e,c)) (mul done q) := by
    unfold rowPrefix
    rw [ht]
    rfl
  obtain ⟨hk,hn⟩ := rowPrefix_support u D E done rest e c q pre.length hp hq
  have hmass := (rowPrefix_mass done rest e c q pre.length).trans hm
  rw [ha] at hk hn hmass
  exact accumulator_bounds u (D+E) B _ hk hn hmass

#print axioms accumulator_bounds
#print axioms ordered_prefix_bounds
end GIR.Complexity.PrefixAdmission
