import GIR.Complexity.Machine.ProducerClusterAdmission

/-! Reusable begin-cluster service with physical replay of the address
archive and live choice paths. The three read-only source ports are
outside the disposable workspace. A fixed relocation may share the
assignment frame with the enclosing producer, but must preserve all
other live ports. In particular no part of this command assumes a
host-provided local width or membership mask. -/
namespace GIR.Complexity.ProducerClusterReplay
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography ProducerControl
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

abbrev Data := State 12 19
abbrev Code := Cmd 12 19

def scratchPorts : List (Fin 19) := [0,1,2,3,4,5,6,7,8,9,10,11,12]

def clearWords (xs : List (Fin 19)) : Code :=
  match xs with
  | [] => .base .skip
  | i::is => .seq (.call (StackRoutines.clearProgram i 0 1)) (clearWords is)

theorem clearWords_eval (xs : List (Fin 19)) (d : Data) :
    ∃ t e, Eval (clearWords xs) t d e ∧
      t ≤ (xs.map (fun i => 2*(d.stacks i).length+3)).sum ∧
      ∀ i, e.stacks i = if i ∈ xs then [] else d.stacks i := by
  induction xs generalizing d with
  | nil => exact ⟨0,d,.base (.skip _),by simp,by intro i; simp⟩
  | cons i is ih =>
    let a : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks i d.stacks⟩
    have ha : Eval (.call (StackRoutines.clearProgram i 0 1))
        (2*(d.stacks i).length+3) d a :=
      .call _ (ListRegisterProgram.clear_run i 0 1 d.regs d.stacks)
    obtain ⟨t,e,he,ht,hout⟩ := ih a
    have hlen (j : Fin 19) : (a.stacks j).length ≤ (d.stacks j).length := by
      by_cases hj : j = i <;> simp [a,StackRoutines.clearStacks,hj]
    have sum_le (ys : List (Fin 19)) :
        (ys.map (fun j => 2*(a.stacks j).length+3)).sum ≤
          (ys.map (fun j => 2*(d.stacks j).length+3)).sum := by
      induction ys with
      | nil => simp
      | cons j js hjs =>
        simp only [List.map_cons,List.sum_cons]
        have h := hlen j
        omega
    refine ⟨_,e,ha.seq he,?_,?_⟩
    · have h := sum_le is
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro j
      rw [hout]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases hji : j = i <;> simp [hj,hji,a,StackRoutines.clearStacks]

def copyPorts : Ports 12 19 := ⟨0,1,2,3,13,14,15⟩
def copy (src dst : Fin 19) : Code := copyWord copyPorts src dst 12

def initializeOutput : Code :=
  .seq (.base (.atom (.set 0 false))) (.base (.atom (.push 7 0)))

theorem initializeOutput_eval (d : Data) (h7 : d.stacks 7 = []) :
    ∃ e, Eval initializeOutput 2 d e ∧
      e.stacks 7 = encodeRecords [] ∧ ∀ i, i ≠ 7 → e.stacks i = d.stacks i := by
  let a := (StructuredProgram.Atom.set (s:=19) (0 : Fin 12) false).eval d
  let e := (StructuredProgram.Atom.push (7 : Fin 19) (0 : Fin 12)).eval a
  refine ⟨e,.seq (.base (.atom _ _)) (.base (.atom _ _)),?_,?_⟩
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h7,Encoding.encodeList]
  · intro i hi
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]

def prepare : Code := .seq (clearWords scratchPorts)
  (.seq (copy 16 0) (.seq (copy 17 2) (.seq (copy 18 8) initializeOutput)))

def localStacks : Fin 16 → Fin 19 := Fin.castAdd 3
theorem localStacks_inj : Function.Injective localStacks := Fin.castAdd_injective 16 3

def preparationCost (d : Data) : Nat :=
  (scratchPorts.map (fun i => 2*(d.stacks i).length+3)).sum+
  (7*(d.stacks 16).length+5)+(7*(d.stacks 17).length+5)+
  (7*(d.stacks 18).length+5)+2

structure Ready (p : Prepared) (axis color old : Nat) (d : Data) : Prop where
  rows : d.stacks 16 = encodeRecords (ProducerCoordinateColumn.preparedRows p)
  axis : d.stacks 17 = radixWord axis
  color : d.stacks 18 = radixWord color
  remaining : d.stacks 13 = List.replicate old true
  budget : d.stacks 14 = List.replicate old true
  path : d.stacks 15 = []

/-- Every disposable stack is cleared and each input word copied by
actual finite instructions. Previous scratch contents contribute to
the allowance. The three live source words and old controller remain. -/
theorem prepare_eval (p : Prepared) (axis color old : Nat) (d : Data)
    (h : Ready p axis color old d) :
    ∃ t e, Eval prepare t d e ∧ t ≤ preparationCost d ∧
      ProducerClusterAdmission.Ready p axis color old (projectState id localStacks e) ∧
      (∀ i : Fin 19, 13 ≤ i.val → e.stacks i = d.stacks i) := by
  obtain ⟨u,a,he,hu,ha⟩ := clearWords_eval scratchPorts d
  have empty (i : Fin 19) (hi : i ∈ scratchPorts) : a.stacks i = [] := by
    rw [ha,if_pos hi]
  have retained (i : Fin 19) (hi : i ∉ scratchPorts) : a.stacks i = d.stacks i := by
    rw [ha,if_neg hi]
  let b := copyWordResult copyPorts 16 0 a
  have hb := copyWord_eval copyPorts 16 0 12 (by decide) (by decide) (by decide)
    (by decide) a (empty 12 (by decide))
  have bf (i : Fin 19) (hi : i ≠ 0) : b.stacks i = a.stacks i :=
    copyWord_stack_frame copyPorts 16 0 i a hi
  let c := copyWordResult copyPorts 17 2 b
  have hc := copyWord_eval copyPorts 17 2 12 (by decide) (by decide) (by decide)
    (by decide) b ((bf 12 (by decide)).trans (empty 12 (by decide)))
  have cf (i : Fin 19) (hi : i ≠ 2) : c.stacks i = b.stacks i :=
    copyWord_stack_frame copyPorts 17 2 i b hi
  let m := copyWordResult copyPorts 18 8 c
  have hm := copyWord_eval copyPorts 18 8 12 (by decide) (by decide) (by decide)
    (by decide) c ((cf 12 (by decide)).trans ((bf 12 (by decide)).trans (empty 12 (by decide))))
  have mf (i : Fin 19) (hi : i ≠ 8) : m.stacks i = c.stacks i :=
    copyWord_stack_frame copyPorts 18 8 i c hi
  have mf' (i : Fin 19) (h0 : i ≠ 0) (h2 : i ≠ 2) (h8 : i ≠ 8) :
      m.stacks i = a.stacks i := (mf i h8).trans ((cf i h2).trans (bf i h0))
  obtain ⟨e,hi,eo,ef⟩ := initializeOutput_eval m
    ((mf' 7 (by decide) (by decide) (by decide)).trans (empty 7 (by decide)))
  have eframe (i : Fin 19) (h0 : i ≠ 0) (h2 : i ≠ 2) (h7 : i ≠ 7) (h8 : i ≠ 8) :
      e.stacks i = a.stacks i := (ef i h7).trans (mf' i h0 h2 h8)
  have b0 : b.stacks 0 = d.stacks 16 := by
    change (copyWordResult copyPorts 16 0 a).stacks 0 = _
    rw [copyWord_output,empty 0 (by decide),List.append_nil,retained 16 (by decide)]
  have c2 : c.stacks 2 = d.stacks 17 := by
    change (copyWordResult copyPorts 17 2 b).stacks 2 = _
    rw [copyWord_output,bf 17 (by decide),bf 2 (by decide),empty 2 (by decide),
      List.append_nil,retained 17 (by decide)]
  have m8 : m.stacks 8 = d.stacks 18 := by
    change (copyWordResult copyPorts 18 8 c).stacks 8 = _
    rw [copyWord_output,cf 18 (by decide),bf 18 (by decide),cf 8 (by decide),
      bf 8 (by decide),empty 8 (by decide),List.append_nil,retained 18 (by decide)]
  have efinal (i : Fin 19) (hh : 13 ≤ i.val) : e.stacks i = d.stacks i := by
    have h0 : i ≠ 0 := by intro he; subst i; omega
    have h2 : i ≠ 2 := by intro he; subst i; omega
    have h7 : i ≠ 7 := by intro he; subst i; omega
    have h8 : i ≠ 8 := by intro he; subst i; omega
    have hn : i ∉ scratchPorts := by
      intro hm
      simp only [scratchPorts,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    exact (eframe i h0 h2 h7 h8).trans (retained i hn)
  have ez (i : Fin 19) (hj : i ∈ scratchPorts) (h0 : i ≠ 0)
      (h2 : i ≠ 2) (h7 : i ≠ 7) (h8 : i ≠ 8) : e.stacks i = [] :=
    (eframe i h0 h2 h7 h8).trans (empty i hj)
  have htrace := he.seq (hb.seq (hc.seq (hm.seq hi)))
  refine ⟨_,e,htrace,?_,?_,efinal⟩
  · unfold preparationCost
    rw [retained 16 (by decide),bf 17 (by decide),retained 17 (by decide),
      cf 18 (by decide),bf 18 (by decide),retained 18 (by decide)]
    omega
  · constructor
    · exact (ef 0 (by decide)).trans ((mf 0 (by decide)).trans ((cf 0 (by decide)).trans (b0.trans h.rows)))
    · exact ez 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (ef 2 (by decide)).trans ((mf 2 (by decide)).trans (c2.trans h.axis))
    · exact ez 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact eo
    · exact (ef 8 (by decide)).trans (m8.trans h.color)
    · exact ez 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact ez 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (efinal 13 (by decide)).trans h.remaining
    · exact (efinal 14 (by decide)).trans h.budget
    · exact (efinal 15 (by decide)).trans h.path

def command : Code := .seq prepare
  (liftCommand ProducerClusterAdmission.command 0 11 id localStacks)

def assignment : Ports 12 19 := ⟨8,9,10,11,13,14,15⟩

/-- Exact replayable cluster entry: the read-only address archive and live
axis/color words survive; the two counters are physically loaded. The
next invocation may start with arbitrary old scratch words. -/
theorem command_eval (p : Prepared) (axis color old : Nat) (d : Data)
    (hadmit : ∀ a ∈ p.placement.variables, axis < a.length)
    (h : Ready p axis color old d) :
    ∃ t e, Eval command t d e ∧
      t ≤ preparationCost d+ProducerClusterAdmission.allowance p axis color old+1 ∧
      e.stacks 10 = ProducerClusterAdmission.membership p axis color ∧
      e.stacks 11 = List.replicate (ProducerClusterAdmission.width p axis color) true ∧
      MaskReady assignment (fun (_ : Unit) _ => True)
        (ProducerClusterAdmission.width p axis color) (ProducerClusterAdmission.width p axis color) () e ∧
      e.stacks 16 = d.stacks 16 ∧ e.stacks 17 = d.stacks 17 ∧ e.stacks 18 = d.stacks 18 ∧
      e.stacks 8 = (binaryNat color).reverse := by
  obtain ⟨u,a,he,hu,ha,hframe⟩ := prepare_eval p axis color old d h
  obtain ⟨v,b,hv,hb,hm,hw,hready,_,hcolor,_⟩ :=
    ProducerClusterAdmission.command_eval p axis color old (projectState id localStacks a) hadmit ha
  let e := embedState id localStacks a b
  have hf := eval_liftCommand_from_state ProducerClusterAdmission.command 0 11 id localStacks a
    Function.injective_id localStacks_inj hb
  have hs (i : Fin 16) : e.stacks (localStacks i) = b.stacks i :=
    embedState_stack id localStacks a b localStacks_inj i
  have hr (i : Fin 12) : e.regs i = b.regs i :=
    embedState_register id localStacks a b Function.injective_id i
  have hout (i : Fin 19) (hi : 16 ≤ i.val) : e.stacks i = d.stacks i := by
    have h' : e.stacks i = a.stacks i := by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      have hj' : (localStacks j).val < 16 := j.isLt
      rw [hj] at hj'
      omega
    exact h'.trans (hframe i (by omega))
  refine ⟨_,e,he.seq hf,by omega,(hs 10).trans hm,(hs 11).trans hw,?_,
    hout 16 (by decide),hout 17 (by decide),hout 18 (by decide),(hs 8).trans hcolor⟩
  obtain ⟨down,running,hR,hD,hN,hC,hP,_⟩ := hready
  exact ⟨down,running,(hr 11).trans hR,(hr 10).trans hD,
    (hs 13).trans hN,(hs 14).trans hC,(hs 15).trans hP,trivial⟩

/-- The convergence branch supplies an injective static relocation. The
assignment registers/stacks are the enclosing assignment controller;
source ports 16,17,18 are the actual address archive and live choice paths. -/
def beginCluster {R S : Nat} (rs : Fin 12 → Fin R) (st : Fin 19 → Fin S) : Cmd R S :=
  liftCommand command 16 11 rs st

def assignmentAt {R S : Nat} (rs : Fin 12 → Fin R) (st : Fin 19 → Fin S) : Ports R S :=
  ⟨rs 8,rs 9,rs 10,rs 11,st 13,st 14,st 15⟩

theorem beginCluster_eval {R S : Nat} (rs : Fin 12 → Fin R) (st : Fin 19 → Fin S)
    (hri : Function.Injective rs) (hsi : Function.Injective st)
    (p : Prepared) (axis color old : Nat) (d : State R S)
    (hadmit : ∀ a ∈ p.placement.variables, axis < a.length)
    (h : Ready p axis color old (projectState rs st d)) :
    ∃ t e, Eval (beginCluster rs st) t d e ∧
      t ≤ preparationCost (projectState rs st d)+ProducerClusterAdmission.allowance p axis color old+2 ∧
      e.stacks (st 10) = ProducerClusterAdmission.membership p axis color ∧
      e.stacks (st 11) = List.replicate (ProducerClusterAdmission.width p axis color) true ∧
      MaskReady (assignmentAt rs st) (fun (_ : Unit) _ => True)
        (ProducerClusterAdmission.width p axis color) (ProducerClusterAdmission.width p axis color) () e ∧
      e.stacks (st 16) = d.stacks (st 16) ∧ e.stacks (st 17) = d.stacks (st 17) ∧
      e.stacks (st 18) = d.stacks (st 18) ∧
      e.stacks (st 8) = (binaryNat color).reverse ∧
      (∀ i, (∀ j, st j ≠ i) → e.stacks i = d.stacks i) ∧
      (∀ i, (∀ j, rs j ≠ i) → e.regs i = d.regs i) := by
  obtain ⟨t,b,he,ht,hm,hw,hready,h16,h17,h18,hcolor⟩ :=
    command_eval p axis color old (projectState rs st d) hadmit h
  let e := embedState rs st d b
  have hs (i : Fin 19) : e.stacks (st i) = b.stacks i :=
    embedState_stack rs st d b hsi i
  have hr (i : Fin 12) : e.regs (rs i) = b.regs i :=
    embedState_register rs st d b hri i
  refine ⟨t+1,e,eval_liftCommand_from_state command 16 11 rs st d hri hsi he,
    by omega,(hs 10).trans hm,(hs 11).trans hw,?_,
    (hs 16).trans h16,(hs 17).trans h17,(hs 18).trans h18,(hs 8).trans hcolor,?_,?_⟩
  · obtain ⟨down,running,hR,hD,hN,hC,hP,_⟩ := hready
    exact ⟨down,running,(hr 11).trans hR,(hr 10).trans hD,
      (hs 13).trans hN,(hs 14).trans hC,(hs 15).trans hP,trivial⟩
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    exact hi j hj
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    exact hi j hj

#print axioms prepare_eval
#print axioms command_eval
#print axioms beginCluster_eval
end GIR.Complexity.ProducerClusterReplay
