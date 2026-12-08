import GIR.Complexity.Representation.OwnerScan
import OAI.Algorithms.SubexponentialSAT.RecordPrograms
import OAI.Algorithms.SubexponentialSAT.ListRegisterProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.BinaryCompareProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.CanonicalWordProgram

/-! Measured coordinate scan using the existing record parser, stack copy
and transfer routines, and binary comparison program. The records contain
the actual little-endian coordinate values, not precomputed low flags. -/
namespace GIR.Complexity.Representation.OwnerRecords
open GIR.Counting
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic

abbrev Data := StructuredProgram.State 11 6
abbrev Code := Cmd 11 6

/-- Ports: framed source, reversed payload, preserved cap, cap copy,
forward coordinate, copy scratch. Register 8 is the iterator's hit flag. -/
def ports : RecordPrograms.Ports 11 6 where
  tag := 9
  present := 10
  found := 8
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def invariant (cap : List Bool) (d : Data) : Prop :=
  d.stacks 2 = cap ∧ d.stacks 3 = [] ∧ d.stacks 4 = [] ∧ d.stacks 5 = []

def low (cap bits : List Bool) : Bool := decide (toNat bits ≤ toNat cap)

def copyCap : Code := .call (StackRoutines.copyProgram 2 3 5 0 1)
def forwardCoordinate : Code := .call (StackRoutines.transferProgram 1 4 0 1)
def cmpRegs : Fin 8 → Fin 11 := Fin.castAdd 3
def cmpStacks : Fin 2 → Fin 6 := ![3,4]

theorem cmpRegs_injective : Function.Injective cmpRegs := Fin.castAdd_injective 8 3
theorem cmpStacks_injective : Function.Injective cmpStacks := by decide

def compare : Code := .call (ProgramLinking.liftProgram BinaryCompareProgram.Compare.program cmpRegs cmpStacks)
def markLow : Code := RecordPrograms.atom (.bnot 8 0)
def callback : Code := .seq copyCap (.seq forwardCoordinate (.seq compare markLow))

def callbackCost (cap bits : List Bool) : Nat := 17*cap.length+13*bits.length+15

/-- The cap is copied, the parser's reversed payload is restored to forward
order, comparison consumes the two work operands, and the inclusive low
flag is the complement of strict cap < coordinate. Parser state is framed. -/
theorem callback_contract (cap : List Bool) :
    RecordPrograms.CallbackContract ports callback (low cap) (callbackCost cap) (invariant cap) := by
  intro bits tail base hi
  let a := RecordPrograms.state ports base false true false tail bits.reverse
  have ha : invariant cap a := by
    simpa [a,invariant,RecordPrograms.state,ports] using hi
  have hap : a.stacks 1 = bits.reverse := by simp [a,ports,RecordPrograms.state]
  have has : a.stacks 0 = tail := by simp [a,ports,RecordPrograms.state]
  let b : Data := ⟨readRegs a.regs 0 1 none,StackRoutines.copyStacks 2 3 a.stacks⟩
  have hb : Eval copyCap (7*cap.length+5) a b := by
    have h := ListRegisterProgram.copy_run (r := 11) (s := 6) 2 3 5 0 1
      (by decide) (by decide) (by decide) (by decide) a.regs a.stacks ha.2.2.2
    rw [ha.1] at h
    exact .call _ h
  have hb3 : b.stacks 3 = cap := by
    simp [b,StackRoutines.copyStacks,ha.1,ha.2.1]
  have hb1 : b.stacks 1 = bits.reverse := by simp [b,StackRoutines.copyStacks,hap]
  have hb4 : b.stacks 4 = [] := by simp [b,StackRoutines.copyStacks,ha.2.2.1]
  let c : Data := ⟨readRegs b.regs 0 1 none,StackRoutines.transferStacks 1 4 b.stacks⟩
  have hc : Eval forwardCoordinate (3*bits.length+3) b c := by
    have h := ListRegisterProgram.transfer_run (r := 11) (s := 6) 1 4 0 1
      (by decide) (by decide) b.regs b.stacks
    rw [hb1,List.length_reverse] at h
    exact .call _ h
  have hc3 : c.stacks 3 = cap := by simp [c,StackRoutines.transferStacks,hb3]
  have hc4 : c.stacks 4 = bits := by simp [c,StackRoutines.transferStacks,hb1,hb4]
  obtain ⟨d,hd,hcmp,hreg,hstack,hclear⟩ := BinaryCompareProgram.compare_call
    cmpRegs cmpStacks cmpRegs_injective cmpStacks_injective c
  change Eval compare (10*max (c.stacks 3).length (c.stacks 4).length+6) c d at hd
  rw [hc3,hc4] at hd
  have hlt : d.regs 0 = true ↔ toNat cap < toNat bits := by
    change d.regs 0 = true ↔ toNat (c.stacks 3) < toNat (c.stacks 4) at hcmp
    simpa [hc3,hc4] using hcmp
  let e : Data := ⟨Function.update d.regs 8 (!(d.regs 0)),d.stacks⟩
  have he : Eval markLow 1 d e := by
    exact .base (.atom _ _)
  have hflag : e.regs 8 = low cap bits := by
    change (!(d.regs 0)) = decide (toNat bits ≤ toNat cap)
    cases hh : d.regs 0 <;> simp_all
  have hcFrame (i : Fin 6) (h1 : i ≠ 1) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      c.stacks i = a.stacks i := by
    simp [c,b,StackRoutines.transferStacks,StackRoutines.copyStacks,h1,h3,h4]
  have heFrame (i : Fin 6) (h1 : i ≠ 1) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      e.stacks i = a.stacks i := by
    change d.stacks i = a.stacks i
    rw [hstack i (by
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h3 hj.symm
      · exact h4 hj.symm)]
    exact hcFrame i h1 h3 h4
  have hePayload : e.stacks 1 = [] := by
    change d.stacks 1 = []
    rw [hstack 1 (by decide)]
    simp [c,StackRoutines.transferStacks]
  have heInv : invariant cap e := by
    refine ⟨(heFrame 2 (by decide) (by decide) (by decide)).trans ha.1,?_,?_,?_⟩
    · exact hclear 0
    · exact hclear 1
    · exact (heFrame 5 (by decide) (by decide) (by decide)).trans ha.2.2.2
  have heTag : e.regs 9 = false := by
    have h := hreg 9 (by decide)
    simpa [e,c,b,a,cmpRegs,readRegs,RecordPrograms.state,ports] using h
  have hePresent : e.regs 10 = true := by
    have h := hreg 10 (by decide)
    simpa [e,c,b,a,cmpRegs,readRegs,RecordPrograms.state,ports] using h
  have heSource : e.stacks 0 = tail :=
    (heFrame 0 (by decide) (by decide) (by decide)).trans has
  have hout : RecordPrograms.state ports e false true (low cap bits) tail [] = e :=
    RecordPrograms.state_eq_self ports e false true _ tail [] heTag hePresent hflag heSource hePayload
  have hcost : 7*cap.length+5+(3*bits.length+3+
      (10*max cap.length bits.length+6+1)) ≤ callbackCost cap bits := by
    have hm : max cap.length bits.length ≤ cap.length+bits.length := by omega
    unfold callbackCost
    omega
  refine ⟨_,e,hcost,heInv,?_⟩
  rw [hout]
  exact hb.seq (hc.seq (hd.seq he))

def scan : Code := RecordPrograms.iterate ports callback

/-- A real measured iterator scan of a framed coordinate sequence.
The first low coordinate is detected; no Boolean oracle is evaluated by
the machine. On a hit, the unread suffix must be accounted for by caller. -/
theorem scan_eval (cap : List Bool) (records : List (List Bool)) (suffix : List Bool)
    (base : Data) (hi : invariant cap base) (v pr f : Bool) :
    ∃ t next, t ≤ (17*cap.length+45)*((ProgramEncoding.encodeRecords records).length+1) ∧
      invariant cap next ∧
      Eval scan t
        (RecordPrograms.state ports base v pr f (Encoding.encodeList id records ++ suffix) [])
        (RecordPrograms.state ports next false true (records.any (low cap))
          (RecordPrograms.unread (low cap) records suffix) []) := by
  obtain ⟨t,next,ht,hn,he⟩ := RecordPrograms.iterate_run ports callback
    (low cap) (callbackCost cap) (invariant cap) (callback_contract cap)
    records suffix base hi v pr f
  have h := RecordPrograms.program_budget_le_input (callbackCost cap) records 13
    (17*cap.length+15) (by intro bits hbits; unfold callbackCost; omega)
  refine ⟨t,next,?_,hn,he⟩
  have heq : 13+(17*cap.length+15)+17 = 17*cap.length+45 := by omega
  rw [heq] at h
  omega

/-- Coordinate split is data preparation, not an ownership certificate.
The caller must still implement/charge splitting at the runtime axis. -/
def prefixWords (e : Exponent) (axis : Nat) : List (List Bool) :=
  (e.take axis).map binaryNat

def targetWords (e : Exponent) (axis : Nat) : List (List Bool) :=
  (e[axis]?.toList).map binaryNat

theorem binaryNat_toNat (n : Nat) : toNat (binaryNat n) = n := by
  rw [← CounterPrograms.value_eq_toNat,← CanonicalWordProgram.ofDigits_eq_value,binaryNat_decode]

theorem low_binary (cap n : Nat) : low (binaryNat cap) (binaryNat n) = decide (n ≤ cap) := by
  simp [low,binaryNat_toNat]

/-- Two scans suffice: an earlier hit rejects, a target hit accepts.
The absent target is represented by an empty record sequence. -/
theorem split_scan_correct (cap axis : Nat) (e : Exponent) :
    (!(prefixWords e axis).any (low (binaryNat cap)) &&
      (targetWords e axis).any (low (binaryNat cap))) = (owner cap e == some axis) := by
  rw [← ownerScan_beq]
  unfold ownerScan prefixWords targetWords
  simp only [List.any_map,Function.comp_def,low_binary]
  cases h : e[axis]? <;> simp

#print axioms callback_contract
#print axioms scan_eval
#print axioms binaryNat_toNat
#print axioms split_scan_correct
end GIR.Complexity.Representation.OwnerRecords
