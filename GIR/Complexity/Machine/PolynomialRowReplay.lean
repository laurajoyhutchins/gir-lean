import GIR.Complexity.Machine.MeasuredPolynomialFold

/-! Charge the replay of the right polynomial for each multiplication
row. An immutable encoded archive is copied onto the empty inner source
cursor using actual stack instructions. The existing typed iterator
then consumes that copy. Outer record ports must be framed by the
eventual pair callback; they are not assumed to be free storage. -/
namespace GIR.Complexity.PolynomialRowReplay
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep rowStep StepContract)

abbrev State := StructuredProgram.State

structure ReplayPorts (r s : Nat) where
  inner : RecordPrograms.Ports r s
  archive : Fin s
  scratch : Fin s
  archive_ne_source : archive ≠ inner.source
  archive_ne_payload : archive ≠ inner.payload
  scratch_ne_source : scratch ≠ inner.source
  scratch_ne_payload : scratch ≠ inner.payload
  archive_ne_scratch : archive ≠ scratch

def replay {r s : Nat} (p : ReplayPorts r s) : Cmd r s :=
  .call (StackRoutines.copyProgram p.archive p.inner.source p.scratch
    p.inner.tag p.inner.present)

/-- The archive stays intact and the scratch is returned empty. Copying
charges the complete encoded right polynomial including its terminator. -/
theorem replay_eval {r s : Nat} (p : ReplayPorts r s)
    (base : State r s) (word : List Bool) (v pr f : Bool)
    (ha : base.stacks p.archive = word) (ht : base.stacks p.scratch = []) :
    Eval (replay p) (7*word.length+5)
      (RecordPrograms.state p.inner base v pr f [] [])
      (RecordPrograms.state p.inner base false false f word []) := by
  let d := RecordPrograms.state p.inner base v pr f [] []
  let e := RecordPrograms.state p.inner base false false f word []
  have ha' : d.stacks p.archive = word :=
    (RecordPrograms.state_stack_frame p.inner base v pr f [] [] p.archive
      p.archive_ne_source p.archive_ne_payload).trans ha
  have ht' : d.stacks p.scratch = [] :=
    (RecordPrograms.state_stack_frame p.inner base v pr f [] [] p.scratch
      p.scratch_ne_source p.scratch_ne_payload).trans ht
  have h := ListRegisterProgram.copy_run p.archive p.inner.source p.scratch
    p.inner.tag p.inner.present p.archive_ne_source p.archive_ne_scratch
    p.scratch_ne_source p.inner.tag_ne_present d.regs d.stacks ht'
  rw [ha'] at h
  have he : (⟨readRegs d.regs p.inner.tag p.inner.present none,
      StackRoutines.copyStacks p.archive p.inner.source d.stacks⟩ : State r s) = e := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      by_cases htag : i = p.inner.tag <;> by_cases hpr : i = p.inner.present <;>
        by_cases hf : i = p.inner.found <;>
        simp_all [d,e,RecordPrograms.state,readRegs,Function.update_apply,
          p.inner.tag_ne_present,p.inner.found_ne_tag,p.inner.found_ne_present,
          Ne.symm p.inner.tag_ne_present]
    · funext i
      by_cases hs : i = p.inner.source
      · subst i
        simp [e,StackRoutines.copyStacks,ha',d,p.inner.source_ne_payload]
      · by_cases hp : i = p.inner.payload
        · subst i
          simp [e,StackRoutines.copyStacks,d,Ne.symm p.inner.source_ne_payload]
        · simp [e,StackRoutines.copyStacks,d,RecordPrograms.state,hs,hp]
  have hrun : Eval (replay p) (7*word.length+5) d
      ⟨readRegs d.regs p.inner.tag p.inner.present none,
        StackRoutines.copyStacks p.archive p.inner.source d.stacks⟩ := .call _ h
  rw [he] at hrun
  exact hrun

def row {r s : Nat} (p : ReplayPorts r s) (pair : Cmd r s) : Cmd r s :=
  .seq (replay p) (RecordPrograms.iterate p.inner pair)

/-- Actual replay plus typed inner fold. The supplied pair contract
must establish its own concrete arithmetic and insertion execution,
including preservation of the archived right input. -/
theorem row_eval {r s : Nat} (p : ReplayPorts r s) (pair : Cmd r s)
    (rel : State r s → Poly → Prop) (cost : Term → Nat)
    (t : Term) (q acc : Poly)
    (h : StepContract p.inner pair encodeTerm (pairStep t) rel cost q)
    (base : State r s) (ha : rel base acc)
    (harchive : base.stacks p.archive = encodeRecords (q.map encodeTerm))
    (hscratch : base.stacks p.scratch = []) (v pr f : Bool) :
    ∃ n next, n ≤ 8+7*(encodeRecords (q.map encodeTerm)).length+
        MeasuredPolynomialFold.budget encodeTerm cost q ∧
      rel next (rowStep q acc t) ∧
      Eval (row p pair) n
        (RecordPrograms.state p.inner base v pr f [] [])
        (RecordPrograms.state p.inner next false true false [] []) := by
  have hcopy := replay_eval p base (encodeRecords (q.map encodeTerm)) v pr f harchive hscratch
  obtain ⟨n,next,hn,hrel,hrun⟩ :=
    MeasuredPolynomialFold.row_eval p.inner pair rel cost t q acc h [] base ha false false f
  rw [List.append_nil] at hrun
  exact ⟨_,next,by omega,hrel,hcopy.seq hrun⟩

/-- Uniform row allowance, including the full preserving source copy
and every parser/guard operation. The per-pair bound is not inferred
from support cardinality alone. -/
theorem row_bound (q : Poly) (cost : Term → Nat) (L B : Nat)
    (hl : ∀ t ∈ q, (encodeTerm t).length ≤ L)
    (hc : ∀ t ∈ q, cost t ≤ B) :
    8+7*(encodeRecords (q.map encodeTerm)).length+
      MeasuredPolynomialFold.budget encodeTerm cost q ≤
        15+(20*L+B+21)*q.length := by
  have hb := MeasuredPolynomialFold.budget_le encodeTerm cost q L B hl hc
  have hlen : (encodeRecords (q.map encodeTerm)).length ≤ 1+(2*L+2)*q.length := by
    have h := encodeRecords_length_le (q.map encodeTerm) L (by
      intro bits hb
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hb
      exact hl t ht)
    simpa using h
  have h7 := Nat.mul_le_mul_left 7 hlen
  have he : (20*L+B+21)*q.length =
      7*((2*L+2)*q.length)+(6*L+B+7)*q.length := by ring
  rw [he]
  rw [Nat.mul_add] at h7
  omega

#print axioms replay_eval
#print axioms row_eval
#print axioms row_bound
end GIR.Complexity.PolynomialRowReplay
