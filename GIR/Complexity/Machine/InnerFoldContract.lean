import GIR.Complexity.Machine.PairReplay

/-! Discharge the inner iterator callback with the actual replay and
pair command. The semantic admission predicate is explicit: it must be
closed under the row's insertions and imply the numeric resource
hypotheses. A later prefix admission proof can specialize it to the
reachable accumulators rather than assuming every polynomial is small. -/
namespace GIR.Complexity.InnerFoldContract
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep StepContract)
open PairReplay (Data)

def relation (t : Term) (q : Poly) (admit : Poly → Prop) (d : Data) (a : Poly) : Prop :=
  PairReplay.ready t a d ∧ d.stacks 24 = [] ∧
  d.stacks 49 = encodeRecords (q.map encodeTerm) ∧ d.stacks 50 = [] ∧
  admit a

theorem state_ready (t : Term) (a : Poly) (d : Data)
    (h : PairReplay.ready t a d) (tail payload : List Bool) :
    PairReplay.ready t a (RecordPrograms.state PairReplay.inner d false true false tail payload) := by
  rcases h with ⟨⟨h0,h10,hlo,h36,hhi⟩,h35,h46,h47⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [PairReplay.view,projectState,PairReplay.stackMap,RecordPrograms.state,PairReplay.inner] using h0
  · simpa [PairReplay.view,projectState,PairReplay.stackMap,RecordPrograms.state,PairReplay.inner] using h10
  · intro i hi h0' h10'
    have hs : (PairReplay.stackMap i).val < 24 := hi
    have hn : PairReplay.stackMap i ≠ 24 := by intro he; rw [he] at hs; omega
    have hn' : PairReplay.stackMap i ≠ 48 := by intro he; rw [he] at hs; omega
    change (RecordPrograms.state PairReplay.inner d false true false tail payload).stacks
      (PairReplay.stackMap i) = []
    rw [RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      _ hn' hn]
    exact hlo i hi h0' h10'
  · exact (RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      36 (by decide) (by decide)).trans h36
  · intro i hi h24 h35' h36'
    have hn : PairReplay.stackMap i ≠ 24 := by
      intro he; apply h24; apply Fin.ext; have hh := congrArg (fun j : Fin 52 => j.val) he; exact hh
    have hn' : PairReplay.stackMap i ≠ 48 := by
      intro he
      have hv := congrArg Fin.val he
      change i.val = 48 at hv
      omega
    change (RecordPrograms.state PairReplay.inner d false true false tail payload).stacks
      (PairReplay.stackMap i) = []
    rw [RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      _ hn' hn]
    exact hhi i hi h24 h35' h36'
  · exact (RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      35 (by decide) (by decide)).trans h35
  · exact (RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      46 (by decide) (by decide)).trans h46
  · exact (RecordPrograms.state_stack_frame PairReplay.inner d false true false tail payload
      47 (by decide) (by decide)).trans h47

theorem contract (H W C D L K N A : Nat) (t : Term) (q : Poly)
    (admit : Poly → Prop)
    (hw : t.1.length ≤ W) (hx : ∀ x ∈ t.1, x ≤ 2^H)
    (hc : t.2.natAbs ≤ 2^C) (hA : (encodeTerm t).length ≤ A)
    (hu : ∀ u ∈ q, t.1.length = u.1.length ∧
      (∀ y ∈ u.1, y ≤ 2^H) ∧ u.2.natAbs ≤ 2^C ∧
      (t.2*u.2).natAbs ≤ 2^D ∧
      (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 u.1)).length ≤ K)
    (ha : ∀ a, admit a →
      (∀ x ∈ a, x.2.natAbs ≤ 2^D) ∧ (∀ x ∈ a, (encodeTerm x).length ≤ L) ∧
      a.length ≤ N)
    (hstep : ∀ u ∈ q, ∀ a, admit a → admit (pairStep t a u)) :
    StepContract PairReplay.inner PairReplay.command encodeTerm (pairStep t)
      (relation t q admit) (fun _ => PairReplay.allowance H W C D L K N A) q := by
  intro u hu' a base tail hrel
  rcases hrel with ⟨hr,h24,h49,h50,hadmit⟩
  rcases hu u hu' with ⟨hlen,hy,hv,hz,hk⟩
  rcases ha a hadmit with ⟨hp,hL,hN⟩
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
  exact ⟨n,e,hn,⟨her,he24,he49,he50,hstep u hu' a hadmit⟩,by rw [hself]; exact he⟩

#print axioms state_ready
#print axioms contract
end GIR.Complexity.InnerFoldContract
