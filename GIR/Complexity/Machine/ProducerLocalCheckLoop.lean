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
  let target := accepted && allPass xs rs eta gamma
  let R : List CheckRow → Data → Prop := fun rows a =>
    ∃ es gs ok, es.length = rows.length ∧ gs.length = rows.length ∧
      (∀ r ∈ rows, r ∈ rs) ∧ (∀ e ∈ es, e ∈ eta) ∧ (∀ g ∈ gs, g ∈ gamma) ∧
      LoopReady xs rows es gs ok a ∧
      (ok && allPass xs rows es gs) = target
  have guard : ∀ rows a, R rows a → a.regs 15 = !rows.isEmpty := by
    rintro rows a ⟨es,gs,ok,_,_,_,_,_,hr,_⟩
    exact hr.guard
  have advance : ∀ r rows a, R (r::rows) a →
      ∃ t next, t + (rows.length*(B+1)+1) + 1 ≤ (r::rows).length*(B+1)+1 ∧
        Eval rowCommand t a next ∧ R rows next := by
    rintro r rows a ⟨es,gs,ok,hes,hgs,hrs,heta,hgamma,hr,htarget⟩
    cases es with
    | nil => simp at hes
    | cons e es =>
      cases gs with
      | nil => simp at hgs
      | cons g gs =>
        have hv := valid r (hrs r (by simp))
        obtain ⟨t,next,ht,hbody,hready⟩ :=
          contract r rows e g es gs ok a (hrs r (by simp))
            (heta e (by simp)) (hgamma g (by simp)) hv.1 hv.2 hr
        refine ⟨t,next,?_,hbody,es,gs,ok && rowPass xs r e g,?_,?_,?_,?_,?_,hready,?_⟩
        · simp only [List.length_cons,Nat.succ_mul]
          omega
        · simpa using hes
        · simpa using hgs
        · intro q hq
          exact hrs q (by simp [hq])
        · intro q hq
          exact heta q (by simp [hq])
        · intro q hq
          exact hgamma q (by simp [hq])
        · simpa [allPass,Bool.and_assoc] using htarget
  obtain ⟨t,next,ht,hloop,hfinal⟩ :=
    measuredList 15 rowCommand (fun rows => rows.length*(B+1)+1)
      R guard advance (by simp) rs d ⟨eta,gamma,accepted,he,hg,
        fun _ hmem => hmem,fun _ hmem => hmem,fun _ hmem => hmem,h,rfl⟩
  obtain ⟨es,gs,ok,hes,hgs,_,_,_,hr,htarget⟩ := hfinal
  have he' : es = [] := List.length_eq_zero_iff.mp (by simpa using hes)
  have hg' : gs = [] := List.length_eq_zero_iff.mp (by simpa using hgs)
  subst es; subst gs
  have hok : ok = target := by simpa [allPass] using htarget
  exact ⟨t,next,ht,hloop,hok ▸ hr⟩

#print axioms loop_eval
end GIR.Complexity.ProducerLocalCheckLoop
