import GIR.Complexity.Machine.ProducerLocalCheckPair
import GIR.Complexity.Machine.MeasuredIteration

/-! Fixed scan of all block/key checks. Input fields are three consecutive
records per key: the two active-side flags, left occurrence indices,
right occurrence indices. The advice cursors are copies of the actual
controller paths in reverse block/key order. The scan consumes one
unary-delimited eta and gamma digit per key, even after rejection.

The static selector archive's construction and the full measured
row-loading invariant remain separate proof obligations. -/
namespace GIR.Complexity.ProducerLocalCheckLoop
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl ProducerLocalCheckSpec

abbrev Data := State 16 15
abbrev Code := Cmd 16 15

def pairRegs : Fin 13 → Fin 16 := Fin.castAdd 3
def pairStacks : Fin 11 → Fin 15 := Fin.castAdd 4
theorem pairRegs_inj : Function.Injective pairRegs := Fin.castAdd_injective 13 3
theorem pairStacks_inj : Function.Injective pairStacks := Fin.castAdd_injective 11 4

def fieldPorts : RecordPrograms.Ports 16 15 where
  tag := 13
  present := 14
  found := 15
  source := 11
  payload := 12
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def digitPorts : Ports 16 15 := ⟨13,14,12,15,13,14,12⟩
def atom (a : StructuredProgram.Atom 16 15) : Code := .base (.atom a)

def readField : Code := .seq (atom (.pop 11 13 14)) (RecordPrograms.reader fieldPorts)
def loadArchive (dst : Fin 15) : Code :=
  .seq readField (.call (StackRoutines.transferProgram 12 dst 13 14))

/-- Field payload is reversed by the framed reader. Pop right then left
into the physical flags expected by the two-sided check. -/
def loadFlags : Code := seqs [readField,atom (.pop 12 10 14),atom (.pop 12 9 14)]

/-- Consume exactly one actual unary-delimited digit, including zero.
The destination may contain the previous key's count; clear it first. -/
def loadDigit (src dst : Fin 15) : Code :=
  seqs [.call (StackRoutines.clearProgram dst 13 14),
    atom (.pop src 13 14),drain digitPorts src dst]

def pair : Code := liftCommand ProducerLocalCheckPair.command 0 3 pairRegs pairStacks

def peek : Code := atom (.peek 11 15 14)
def rowCommand : Code :=
  seqs [loadFlags,loadArchive 0,loadArchive 1,loadDigit 13 10,loadDigit 14 9,pair,
    .call (StackRoutines.clearProgram 9 13 14),
    .call (StackRoutines.clearProgram 10 13 14),peek]

def loop : Code := .while 15 rowCommand
def command : Code := seqs [atom (.set 11 true),peek,loop,atom (.pop 11 13 14)]

abbrev fields := CheckRow.fields

def archive (rs : List CheckRow) : List Bool := encodeRecords (rs.flatMap fields)

def rowPass (xs : List Bool) (r : CheckRow) (eta gamma : Nat) : Bool :=
  ProducerLocalCheckPair.passed xs r.leftIds r.rightIds eta gamma r.left r.right

def allPass (xs : List Bool) (rs : List CheckRow) (eta gamma : List Nat) : Bool :=
  (rs.zip (eta.zip gamma)).all (fun (r,e,g) => rowPass xs r e g)

structure LoopReady (xs : List Bool) (rs : List CheckRow) (eta gamma : List Nat)
    (accepted : Bool) (d : Data) : Prop where
  rows : d.stacks 11 = archive rs
  eta : d.stacks 13 = radixWords eta
  gamma : d.stacks 14 = radixWords gamma
  assignment : d.stacks 3 = xs
  payload : d.stacks 12 = []
  workspace : ∀ i : Fin 15, i.val < 11 → i ≠ 3 → d.stacks i = []
  accepted_eq : d.regs 11 = accepted
  guard : d.regs 15 = !rs.isEmpty

/-- One actual loop-body proof must include parsing the three record
fields and consuming the two live advice digits. This is not a semantic
advance function: it requires Eval of the fixed rowCommand. -/
def RowContract (xs : List Bool) (B : Nat)
    (rows : List CheckRow) (etas gammas : List Nat) : Prop :=
  ∀ r rs eta gamma es gs accepted d,
    r ∈ rows → eta ∈ etas → gamma ∈ gammas →
    (∀ j ∈ r.leftIds, j < xs.length) →
    (∀ j ∈ r.rightIds, j < xs.length) →
    LoopReady xs (r::rs) (eta::es) (gamma::gs) accepted d →
    ∃ t e, t ≤ B ∧ Eval rowCommand t d e ∧
      LoopReady xs rs es gs (accepted && rowPass xs r eta gamma) e

/-- All keys are checked in the exact same order as the physical advice
paths. No early termination or accidental truncation of either vector. -/
theorem loop_eval (xs : List Bool) (B : Nat)
    (rs : List CheckRow) (eta gamma : List Nat) (accepted : Bool) (d : Data)
    (contract : RowContract xs B rs eta gamma)
    (he : eta.length = rs.length) (hg : gamma.length = rs.length)
    (valid : ∀ r ∈ rs, (∀ j ∈ r.leftIds, j < xs.length) ∧
      (∀ j ∈ r.rightIds, j < xs.length))
    (h : LoopReady xs rs eta gamma accepted d) :
    ∃ t e, t ≤ rs.length*(B+1)+1 ∧ Eval loop t d e ∧
      LoopReady xs [] [] [] (accepted && allPass xs rs eta gamma) e := by
  let triples := rs.zip (eta.zip gamma)
  obtain ⟨hr,hea,hga⟩ := alignedZip3 rs eta gamma he hg
  have hlen : triples.length = rs.length := by
    have hh := congrArg List.length hr
    simpa [triples] using hh
  let observe := fun a : Data => a.regs 11
  let pass := fun t : CheckRow × Nat × Nat => rowPass xs t.1 t.2.1 t.2.2
  let admitted := fun (ts : List (CheckRow × Nat × Nat)) (a : Data) =>
    (∀ t ∈ ts, t ∈ triples) ∧
      LoopReady xs (ts.map Prod.fst) (ts.map fun t => t.2.1)
        (ts.map fun t => t.2.2) (observe a) a
  have initial : admitted triples d := by
    refine ⟨fun _ ht => ht,?_⟩
    change LoopReady xs (triples.map Prod.fst) (triples.map fun t => t.2.1)
      (triples.map fun t => t.2.2) (d.regs 11) d
    rw [hr,hea,hga,h.accepted_eq]
    exact h
  have guard : ∀ ts a, admitted ts a → a.regs 15 = !ts.isEmpty := by
    intro ts a ha
    have hguard := ha.2.guard
    cases ts <;> exact hguard
  have advance : ∀ t ts a, admitted (t::ts) a →
      ∃ n next, n + (ts.length*(B+1)+1) + 1 ≤ (t::ts).length*(B+1)+1 ∧
        Eval rowCommand n a next ∧ admitted ts next ∧
        observe next = (observe a && pass t) := by
    intro t ts a ha
    have ht := ha.1 t (by simp)
    have hm : t.1 ∈ rs := by
      rw [← hr]
      exact List.mem_map.mpr ⟨t,ht,rfl⟩
    have hme : t.2.1 ∈ eta := by
      rw [← hea]
      exact List.mem_map.mpr ⟨t,ht,rfl⟩
    have hmg : t.2.2 ∈ gamma := by
      rw [← hga]
      exact List.mem_map.mpr ⟨t,ht,rfl⟩
    obtain ⟨n,next,hn,hbody,hready⟩ :=
      contract t.1 (ts.map Prod.fst) t.2.1 t.2.2
        (ts.map fun t => t.2.1) (ts.map fun t => t.2.2)
        (observe a) a hm hme hmg (valid t.1 hm).1 (valid t.1 hm).2 ha.2
    refine ⟨n,next,?_,hbody,⟨fun q hq => ha.1 q (by simp [hq]),?_⟩,hready.accepted_eq⟩
    · simp only [List.length_cons,Nat.succ_mul]
      omega
    · change LoopReady xs (ts.map Prod.fst) (ts.map fun t => t.2.1)
        (ts.map fun t => t.2.2) (next.regs 11) next
      rw [hready.accepted_eq]
      exact hready
  obtain ⟨n,next,hn,hloop,hfinal,hvalue⟩ :=
    measuredListFold 15 rowCommand (fun ts => ts.length*(B+1)+1)
      admitted observe (fun ok t => ok && pass t) guard advance (by simp)
      triples d initial
  rw [hlen] at hn
  have hok : next.regs 11 = (accepted && allPass xs rs eta gamma) := by
    change next.regs 11 = _
    rw [foldl_and_all] at hvalue
    simpa [observe,pass,triples,allPass,h.accepted_eq] using hvalue
  refine ⟨n,next,hn,hloop,?_⟩
  have hready : LoopReady xs [] [] [] (next.regs 11) next := hfinal.2
  rw [← hok]
  exact hready

#print axioms loop_eval
end GIR.Complexity.ProducerLocalCheckLoop
