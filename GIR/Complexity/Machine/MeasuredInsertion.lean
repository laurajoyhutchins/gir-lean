import GIR.Complexity.Machine.InsertionReset

/-! Full serialized sparse insertion. Search, signed addition,
replacement, terminal splice and reset are fixed finite commands.
The resource inequality pays for the actual physical workspace reset. -/
namespace GIR.Complexity.MeasuredInsertion
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open InsertionCoefficientRouting (Data Code)
open InsertionRecordIterator (records search)

def work : Code := .seq InsertionScan.command InsertionFinish.command
def command : Code := .seq work InsertionReset.command

def ready (k : Exponent) (c : Int) (p : Poly) (d : Data) : Prop :=
  d.stacks 0 = encodeRecords (records p) ∧
  d.stacks 7 = (InsertionKeyMachine.keyPayload k).reverse ∧
  d.stacks 12 = binaryNat c.natAbs ∧ d.regs 24 = decide (c < 0) ∧
  d.stacks 10 = [false] ∧
  (∀ i : Fin 24, i ≠ 0 → i ≠ 7 → i ≠ 10 → i ≠ 12 → d.stacks i = [])

def workBudget (k : Exponent) (c : Int) (H : Nat) (p : Poly) : Nat :=
  7+RecordPrograms.budget (InsertionRecordIterator.cost k H) (records p)+
    InsertionFinish.finishBudget k c (search k [] p).1 (search k [] p).2

theorem work_eval (k : Exponent) (c : Int) (H : Nat) (p : Poly) (d : Data)
    (hd : ready k c p d)
    (hp : ∀ term ∈ p, (termWords binaryNat term).magnitude.length ≤ H) :
    ∃ t b, Eval work t d b ∧ t ≤ workBudget k c H p ∧
      b.stacks 0 = encodeRecords (records (insertTerm k c p)) := by
  obtain ⟨h0,h7,h12,h24,h10,hclean⟩ := hd
  have hc (i : Fin 24) (h0 : i ≠ 0) (h7 : i ≠ 7) (h10 : i ≠ 10) (h12 : i ≠ 12) :
      d.stacks i = [] := hclean i h0 h7 h10 h12
  have hi : InsertionRecordIterator.invariant k H (InsertionScan.view d) := by
    refine ⟨?_,?_,?_,?_,?_,h7,?_,?_⟩
    · exact hc 2 (by decide) (by decide) (by decide) (by decide)
    · exact hc 3 (by decide) (by decide) (by decide) (by decide)
    · change (d.stacks 4).length ≤ H
      rw [hc 4 (by decide) (by decide) (by decide) (by decide)]
      simp
    · exact hc 5 (by decide) (by decide) (by decide) (by decide)
    · exact hc 6 (by decide) (by decide) (by decide) (by decide)
    · exact hc 8 (by decide) (by decide) (by decide) (by decide)
    · exact hc 9 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n,a,ha,hn,hf,ha0,ha10,hret,hst,hrg,ha7⟩ :=
    InsertionScan.command_eval k H p d hi hp h0
      (hc 1 (by decide) (by decide) (by decide) (by decide))
      h10 (hc 4 (by decide) (by decide) (by decide) (by decide))
  have har : InsertionCoefficientRouting.ready a := by
    intro i hi'
    have hport : ∀ j : Fin 8, 2 ≤ j.val →
        13 ≤ (InsertionCoefficientRouting.stackMap j).val := by decide
    have hv := hport i hi'
    rw [hst _ (by omega)]
    apply hclean <;> intro he <;> rw [he] at hv <;> omega
  have hac : ∀ i : Fin 24, 19 ≤ i.val → a.stacks i = [] := by
    intro i hi'
    rw [hst i (by omega)]
    apply hclean <;> intro he <;> rw [he] at hi' <;> omega
  have ha12 := (hst 12 (by decide)).trans h12
  have ha24 := (hrg 24 (by decide) (by decide)).trans h24
  obtain ⟨m,b,hb,hm,hb0,_,_⟩ :=
    InsertionFinish.command_eval k c (search k [] p).1 (search k [] p).2
      a har ha12 ha24 hf hret ha7 ha10 ha0 hac
  refine ⟨n+m,b,ha.seq hb,?_,?_⟩
  · unfold workBudget
    omega
  · rw [hb0,InsertionFinish.splice_search,InsertionCursor.insert_value]

/-- Actual complete insertion with reusable empty scratch. The
potential bound includes the measured cleanup, while preserving the
entire encoded output polynomial on its physical port. -/
theorem command_eval (k : Exponent) (c : Int) (H : Nat) (p : Poly) (d : Data)
    (hd : ready k c p d)
    (hp : ∀ term ∈ p, (termWords binaryNat term).magnitude.length ≤ H) :
    ∃ t e, Eval command t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+3*workBudget k c H p+75 ∧
      e.stacks 0 = encodeRecords (records (insertTerm k c p)) ∧
      e.stacks 10 = [false] ∧
      (∀ i : Fin 24, i ≠ 0 → i ≠ 10 → e.stacks i = []) := by
  obtain ⟨n,b,hb,hn,hb0⟩ := work_eval k c H p d hd hp
  obtain ⟨m,e,he,hm,he0,he10,hempty⟩ := InsertionReset.command_eval b
  have htrace := compiled_halt_trace hb 0 0
  have hvol := trace_dataBits (compiled work 0 0) htrace
  change stackBits b.stacks ≤ stackBits d.stacks+(n+1) at hvol
  exact ⟨n+m,e,hb.seq he,by omega,he0.trans hb0,he10,hempty⟩

#print axioms work_eval
#print axioms command_eval
end GIR.Complexity.MeasuredInsertion
