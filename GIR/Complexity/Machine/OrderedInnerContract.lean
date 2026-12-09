import GIR.Complexity.Machine.OrderedPolynomialFold

/-! Ordered inner callback: resource admission is required only at the
actual prefix, so finite mass estimates do not need to be closed under
arbitrary repeated insertions. -/
namespace GIR.Complexity.InnerFoldContract
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep)
open PairReplay (Data)

theorem prefix_contract (H W C D L K N A : Nat) (t : Term) (q : Poly)
    (initial : Poly)
    (hw : t.1.length ≤ W) (hx : ∀ x ∈ t.1, x ≤ 2^H)
    (hc : t.2.natAbs ≤ 2^C) (hA : (encodeTerm t).length ≤ A)
    (hu : ∀ u ∈ q, t.1.length = u.1.length ∧
      (∀ y ∈ u.1, y ≤ 2^H) ∧ u.2.natAbs ≤ 2^C ∧
      (t.2*u.2).natAbs ≤ 2^D ∧
      (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 u.1)).length ≤ K)
    (ha : ∀ pre u rest, q = pre ++ u::rest →
      (∀ x ∈ pre.foldl (pairStep t) initial, x.2.natAbs ≤ 2^D) ∧
      (∀ x ∈ pre.foldl (pairStep t) initial, (encodeTerm x).length ≤ L) ∧
      (pre.foldl (pairStep t) initial).length ≤ N) :
    OrderedPolynomialFold.PrefixContract PairReplay.inner PairReplay.command encodeTerm (pairStep t)
      (relation t q (fun _ => True)) (fun _ => PairReplay.allowance H W C D L K N A) q initial := by
  intro pre u rest hsplit base tail hrel
  let a := pre.foldl (pairStep t) initial
  have hu' : u ∈ q := by rw [hsplit]; simp
  rcases hrel with ⟨hr,h24,h49,h50,hadmit⟩
  rcases hu u hu' with ⟨hlen,hy,hv,hz,hk⟩
  rcases ha pre u rest hsplit with ⟨hp,hL,hN⟩
  let d := RecordPrograms.state PairReplay.inner base false true false tail (encodeTerm u).reverse
  have hd : PairReplay.ready t a d := state_ready t a base hr tail (encodeTerm u).reverse
  have hdu : d.stacks 24 = (encodeTerm u).reverse := by
    simp [d,RecordPrograms.state,PairReplay.inner]
  have hdf : d.regs 64 = false := by simp [d,RecordPrograms.state,PairReplay.inner]
  obtain ⟨n,e,he,hn,her,he24,he62,he63,he64,hframe,_⟩ :=
    PairReplay.command_eval H W C D L K N A t u a d hd hdu hdf
      hlen hw hx hy hc hv hz hp hL hk hN hA
  have he48 : e.stacks 48 = tail := by
    rw [hframe 48 (by decide)]
    simp [d,RecordPrograms.state,PairReplay.inner]
  have he49 : e.stacks 49 = encodeRecords (q.map encodeTerm) := by
    rw [hframe 49 (by decide)]
    exact (RecordPrograms.state_stack_frame PairReplay.inner base false true false tail
      (encodeTerm u).reverse 49 (by decide) (by decide)).trans h49
  have he50 : e.stacks 50 = [] := by
    rw [hframe 50 (by decide)]
    exact (RecordPrograms.state_stack_frame PairReplay.inner base false true false tail
      (encodeTerm u).reverse 50 (by decide) (by decide)).trans h50
  have hself : RecordPrograms.state PairReplay.inner e false true false tail [] = e :=
    RecordPrograms.state_eq_self PairReplay.inner e false true false tail []
      he62 he63 he64 he48 he24
  exact ⟨n,e,hn,⟨her,he24,he49,he50,True.intro⟩,by rw [hself]; exact he⟩


#print axioms prefix_contract
end GIR.Complexity.InnerFoldContract
