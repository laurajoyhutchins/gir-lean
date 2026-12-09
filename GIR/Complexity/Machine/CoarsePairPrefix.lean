import GIR.Complexity.Machine.CoarsePairSimulation
import GIR.Complexity.Polynomial.PrefixPolynomialStorage

/-! Instantiate the measured pair contract at *every* partial row of
the real nested multiplication. Both operand masses are bounded
separately as well as their product: if one polynomial is zero, the
product mass alone cannot bound the other operand. -/
namespace GIR.Complexity.CoarseSimulation
open GIR.Counting GIR.Algebra GIR.Scheme PrefixPolynomialStorage
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open StructuredCalls

def pairPrefixDimension (u D E B : Nat) : Nat :=
  let H := upperExponent (D+E)
  let L := TermProductPreparation.inputWidth H u B
  let K := 1+(2*(H+2)+2)*u
  let N := (D+E+1)^u
  H+u+B+L+K+N+2

theorem prefix_pair_block (u D E B : Nat)
    (done rest q : Poly) (xs ys : Exponent) (c v : Int) (j : Nat)
    (hp : KeysWithin (BoundedKey u D) (done++(xs,c)::rest))
    (hq : KeysWithin (BoundedKey u E) q)
    (hleft : coefficientMass (done++(xs,c)::rest) ≤ 2^B)
    (hright : coefficientMass q ≤ 2^B)
    (hm : coefficientMass (done++(xs,c)::rest)*coefficientMass q ≤ 2^B)
    (hnext : q.take (j+1) = q.take j++[(ys,v)])
    (d : TermProductRouting.Data)
    (hd : MeasuredPairInsertion.ready (rowPrefix done xs c q j) d)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse) :
    ∃ t e, MacroCmd.Run (localAllowance 3000 5 (pairPrefixDimension u D E B))
      (.block MeasuredPairInsertion.command) 1 t d e ∧
      MeasuredPairInsertion.ready (rowPrefix done xs c q (j+1)) e ∧
      e.stacks 24 = [] ∧ e.stacks 35 = [] := by
  let P := done++(xs,c)::rest
  let a := rowPrefix done xs c q j
  let H := upperExponent (D+E)
  let L := TermProductPreparation.inputWidth H u B
  let K := 1+(2*(H+2)+2)*u
  let N := (D+E+1)^u
  let M := H+u+B+L+K+N
  have hmem : (xs,c) ∈ P := by simp [P]
  have hmem' : (ys,v) ∈ q := by
    have ht : (ys,v) ∈ q.take (j+1) := by rw [hnext]; simp
    exact List.mem_of_mem_take ht
  have hx := hp xs (List.mem_map.mpr ⟨(xs,c),hmem,rfl⟩)
  have hy := hq ys (List.mem_map.mpr ⟨(ys,v),hmem',rfl⟩)
  have hlen : xs.length = ys.length := hx.1.trans hy.1.symm
  have hx' : ∀ x ∈ xs, x ≤ 2^H := by
    intro x h
    exact (hx.2 x h).trans ((Nat.le_add_right D E).trans (le_two_pow_upperExponent (D+E)))
  have hy' : ∀ y ∈ ys, y ≤ 2^H := by
    intro y h
    exact (hy.2 y h).trans ((Nat.le_add_left E D).trans (le_two_pow_upperExponent (D+E)))
  have hc := storedCoefficient_le_mass P xs c hmem
  have hv := storedCoefficient_le_mass q ys v hmem'
  have hz : (c*v).natAbs ≤ 2^B := by
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hc hv).trans hm
  obtain ⟨ha,hn⟩ := rowPrefix_support u D E done rest xs c q j hp hq
  have hmass : coefficientMass a ≤ 2^B := (rowPrefix_mass done rest xs c q j).trans hm
  have hcoeff : ∀ t ∈ a, t.2.natAbs ≤ 2^B := by
    intro t ht
    exact (storedCoefficient_le_mass a t.1 t.2 ht).trans hmass
  have hrecord : ∀ t ∈ a, (termWords binaryNat t).payload.length ≤ L := by
    intro t ht
    have hk := ha t.1 (List.mem_map.mpr ⟨t,ht,rfl⟩)
    exact TermProductPreparation.inputWidth_le H u B t.1 t.2
      (Nat.le_of_eq hk.1) (fun x h => (hk.2 x h).trans (le_two_pow_upperExponent (D+E)))
      (hcoeff t ht)
  have hkey : (InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).length ≤ K :=
    TermProductPreparation.productKeyWidth_le H u xs ys hlen (Nat.le_of_eq hx.1) hx' hy'
  have hcount : a.length ≤ N := bounded_support_length_le u (D+E) a hn ha
  obtain ⟨t,e,he,hrdy,h24,h35⟩ := pair_block H u B B L K N M
    (pairPrefixDimension u D E B) xs ys c v a d hd hl hr hlen (Nat.le_of_eq hx.1)
    hx' hy' (hc.trans hleft) (hv.trans hright) hz hcoeff hrecord hkey hcount
    (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by rfl)
  have hstep : rowPrefix done xs c q (j+1) =
      insertTerm (List.zipWith (·+·) xs ys) (c*v) a := by
    simp only [a,rowPrefix,hnext,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact ⟨t,e,he,hstep.symm ▸ hrdy,h24,h35⟩

#print axioms prefix_pair_block
end GIR.Complexity.CoarseSimulation
