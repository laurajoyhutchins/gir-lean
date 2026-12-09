import GIR.Complexity.Machine.PrefixAdmission

/-! Frame the actual outer iterator controls across an entire inner
row. The archive and its cursor cannot be silently changed by the
existential state returned by the generic ordered fold. -/
namespace GIR.Complexity.InnerFoldContract
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep rowStep)
open PairReplay (Data Code)

def framedRelation (t : Term) (q : Poly) (outerTail : List Bool)
    (d : Data) (a : Poly) : Prop :=
  relation t q (fun _ => True) d a ∧ d.stacks 51 = outerTail ∧
    d.regs 65 = false ∧ d.regs 66 = true ∧ d.regs 67 = false

theorem framed_prefix_contract (H W C D L K N A : Nat) (t : Term) (q : Poly)
    (initial : Poly) (outerTail : List Bool)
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
      (framedRelation t q outerTail) (fun _ => PairReplay.allowance H W C D L K N A) q initial := by
  intro pre u rest hsplit base tail hrel
  let a := pre.foldl (pairStep t) initial
  have hu' : u ∈ q := by rw [hsplit]; simp
  rcases hrel with ⟨⟨hr,h24,h49,h50,_⟩,h51,h65,h66,h67⟩
  rcases hu u hu' with ⟨hlen,hy,hv,hz,hk⟩
  rcases ha pre u rest hsplit with ⟨hp,hL,hN⟩
  let d := RecordPrograms.state PairReplay.inner base false true false tail (encodeTerm u).reverse
  have hd : PairReplay.ready t a d := state_ready t a base hr tail (encodeTerm u).reverse
  have hdu : d.stacks 24 = (encodeTerm u).reverse := by
    simp [d,RecordPrograms.state,PairReplay.inner]
  have hdf : d.regs 64 = false := by simp [d,RecordPrograms.state,PairReplay.inner]
  obtain ⟨n,e,he,hn,her,he24,he62,he63,he64,hframe,hrframe⟩ :=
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
  have he51 : e.stacks 51 = outerTail := by
    rw [hframe 51 (by decide)]
    exact (RecordPrograms.state_stack_frame PairReplay.inner base false true false tail
      (encodeTerm u).reverse 51 (by decide) (by decide)).trans h51
  have he65 : e.regs 65 = false := by
    rw [hrframe 65 (by decide)]
    simpa [d,RecordPrograms.state,PairReplay.inner] using h65
  have he66 : e.regs 66 = true := by
    rw [hrframe 66 (by decide)]
    simpa [d,RecordPrograms.state,PairReplay.inner] using h66
  have he67 : e.regs 67 = false := by
    rw [hrframe 67 (by decide)]
    simpa [d,RecordPrograms.state,PairReplay.inner] using h67
  exact ⟨n,e,hn,⟨⟨her,he24,he49,he50,True.intro⟩,he51,he65,he66,he67⟩,
    by rw [hself]; exact he⟩



/-- Replay the complete right archive and execute the ordered inner
iterator. The admitted prefix requirements are explicit, not a
closure assumption on arbitrary accumulators. -/
theorem framed_row_eval (H W C D L K N A : Nat) (t : Term) (q initial : Poly)
    (outerTail : List Bool) (base : Data)
    (hrel : framedRelation t q outerTail base initial)
    (hw : t.1.length ≤ W) (hx : ∀ x ∈ t.1, x ≤ 2^H)
    (hc : t.2.natAbs ≤ 2^C) (hA : (encodeTerm t).length ≤ A)
    (hu : ∀ u ∈ q, t.1.length = u.1.length ∧
      (∀ y ∈ u.1, y ≤ 2^H) ∧ u.2.natAbs ≤ 2^C ∧
      (t.2*u.2).natAbs ≤ 2^D ∧
      (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 u.1)).length ≤ K)
    (ha : ∀ pre u rest, q = pre ++ u::rest →
      (∀ x ∈ pre.foldl (pairStep t) initial, x.2.natAbs ≤ 2^D) ∧
      (∀ x ∈ pre.foldl (pairStep t) initial, (encodeTerm x).length ≤ L) ∧
      (pre.foldl (pairStep t) initial).length ≤ N)
    (v pr f : Bool) :
    ∃ n next, n ≤ 8+7*(encodeRecords (q.map encodeTerm)).length+
      MeasuredPolynomialFold.budget encodeTerm (fun _ => PairReplay.allowance H W C D L K N A) q ∧
      framedRelation t q outerTail next (rowStep q initial t) ∧
      Eval (PolynomialRowReplay.row PairReplay.replayPorts PairReplay.command) n
        (RecordPrograms.state PairReplay.inner base v pr f [] [])
        (RecordPrograms.state PairReplay.inner next false true false [] []) := by
  have hcontract := framed_prefix_contract H W C D L K N A t q initial outerTail
    hw hx hc hA hu ha
  have hcopy := PolynomialRowReplay.replay_eval PairReplay.replayPorts base
    (encodeRecords (q.map encodeTerm)) v pr f hrel.1.2.2.1 hrel.1.2.2.2.1
  obtain ⟨n,next,hn,hnrel,he⟩ :=
    OrderedPolynomialFold.iterate_eval PairReplay.inner PairReplay.command
      encodeTerm (pairStep t) (framedRelation t q outerTail)
      (fun _ => PairReplay.allowance H W C D L K N A) q initial hcontract
      [] base hrel false false f
  rw [List.append_nil] at he
  exact ⟨_,next,by omega,hnrel,hcopy.seq he⟩

#print axioms framed_prefix_contract
#print axioms framed_row_eval
end GIR.Complexity.InnerFoldContract
