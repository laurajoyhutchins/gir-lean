import GIR.Complexity.Machine.SignedUnitRecord

/-! Compose the signed unit generator with the measured accumulation
row. Width archive 52 is preserved; 53 is the consumed width copy and
54 is copy scratch. The generated record goes directly to row payload
46, with row scratch 47 used for coordinate construction. Four extra
registers isolate unit-generation control from all row controls. -/
namespace GIR.Complexity.SignedAccumulationRuntime
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding

abbrev Data := StructuredProgram.State 72 55
abbrev Code := Cmd 72 55

def rowRegs : Fin 68 → Fin 72 := Fin.castAdd 4
def rowStacks : Fin 52 → Fin 55 := Fin.castAdd 3
def unitRegs : Fin 4 → Fin 72 := ![68,69,70,71]
def unitStacks : Fin 3 → Fin 55 := ![53,47,46]
theorem rowRegs_inj : Function.Injective rowRegs := Fin.castAdd_injective 68 4
theorem rowStacks_inj : Function.Injective rowStacks := Fin.castAdd_injective 52 3
theorem unitRegs_inj : Function.Injective unitRegs := by decide
theorem unitStacks_inj : Function.Injective unitStacks := by decide

def view (d : Data) := projectState rowRegs rowStacks d
def copyWidth : Code := .call (StackRoutines.copyProgram 52 53 54 68 69)
def generate : Code := liftCommand SignedUnitRecord.command 0 2 unitRegs unitStacks
def accumulate : Code := liftCommand MeasuredPolynomialAccumulation.command 46 0 rowRegs rowStacks
def command : Code := .seq (.seq copyWidth generate) accumulate

theorem copyWidth_eval (d : Data) (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = []) :
    ∃ a, Eval copyWidth (7*(d.stacks 52).length+5) d a ∧
      a.stacks = Function.update d.stacks 53 (d.stacks 52) ∧
      a.regs = readRegs d.regs 68 69 none := by
  let a : Data := ⟨readRegs d.regs 68 69 none,StackRoutines.copyStacks 52 53 d.stacks⟩
  refine ⟨a,.call _ (ListRegisterProgram.copy_run 52 53 54 68 69
    (by decide) (by decide) (by decide) (by decide) d.regs d.stacks h54),?_,rfl⟩
  funext i
  by_cases hi : i = 53
  · subst i; simp [a,StackRoutines.copyStacks,h53]
  · simp [a,StackRoutines.copyStacks,hi]

/-- The exact generated unit occupies the outer payload, with every
other row stack and all outer registers unchanged. -/
theorem prepare_eval (W : Nat) (z : Int) (d : Data)
    (hz : z.natAbs = 1) (hs : d.regs 71 = decide (z < 0))
    (hw : d.stacks 52 = List.replicate W true)
    (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = [])
    (h46 : d.stacks 46 = []) (h47 : d.stacks 47 = []) :
    ∃ n b, Eval (.seq copyWidth generate) n d b ∧
      n ≤ 29*W+35 ∧
      b.stacks 46 = (MeasuredPolynomialFold.encodeTerm
        (MeasuredPolynomialAccumulation.unit W z)).reverse ∧
      (∀ i : Fin 52, i ≠ 46 → (view b).stacks i = (view d).stacks i) ∧
      (view b).regs = (view d).regs ∧ b.stacks 52 = d.stacks 52 ∧
      b.stacks 53 = [] ∧ b.stacks 54 = [] := by
  obtain ⟨a,ha,has,har⟩ := copyWidth_eval d h53 h54
  let u := projectState unitRegs unitStacks a
  have hu0 : u.stacks 0 = List.replicate W true := by
    change a.stacks 53 = _
    simp [has,hw]
  have hu1 : u.stacks 1 = [] := by change a.stacks 47 = _; simp [has,h47]
  have hu2 : u.stacks 2 = [] := by change a.stacks 46 = _; simp [has,h46]
  have hus : u.regs 3 = decide (z < 0) := by
    change a.regs 71 = _
    simp [har,readRegs,hs]
  obtain ⟨m,v,hv,hm,hv0,hv1,hv2⟩ :=
    SignedUnitRecord.command_eval W z u hz hus hu0 hu1 hu2
  let b := embedState unitRegs unitStacks a v
  have hb := eval_liftCommand_from_state SignedUnitRecord.command 0 2
    unitRegs unitStacks a unitRegs_inj unitStacks_inj hv
  have hst (i : Fin 3) : b.stacks (unitStacks i) = v.stacks i :=
    embedState_stack unitRegs unitStacks a v unitStacks_inj i
  have hframe (i : Fin 55) (h53' : i ≠ 53) (h47' : i ≠ 47) (h46' : i ≠ 46) :
      b.stacks i = d.stacks i := by
    rw [show b.stacks i = a.stacks i from by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      fin_cases j
      · exact h53' hj.symm
      · exact h47' hj.symm
      · exact h46' hj.symm,has,Function.update_of_ne h53']
  have hlen : (d.stacks 52).length = W := by simp [hw]
  refine ⟨_,b,ha.seq hb,?_,(hst 2).trans hv2,?_,?_,
    hframe 52 (by decide) (by decide) (by decide),(hst 0).trans hv0,
    (hframe 54 (by decide) (by decide) (by decide)).trans h54⟩
  · rw [hlen]
    unfold SignedUnitRecord.allowance at hm
    omega
  · intro i hi
    change b.stacks (rowStacks i) = d.stacks (rowStacks i)
    by_cases h47' : i = 47
    · subst i
      exact (hst 1).trans (hv1.trans h47.symm)
    · have hval : (rowStacks i).val < 52 := i.isLt
      apply hframe
      · intro h; rw [h] at hval; omega
      · intro h; apply h47'; apply Fin.ext
        exact congrArg (fun j : Fin 55 => j.val) h
      · intro h; apply hi; apply Fin.ext
        exact congrArg (fun j : Fin 55 => j.val) h
  · funext i
    change b.regs (rowRegs i) = d.regs (rowRegs i)
    have hval : (rowRegs i).val < 68 := i.isLt
    have hne : ¬ ∃ j, unitRegs j = rowRegs i := by
      rintro ⟨j,hj⟩
      have hjval := congrArg (fun j : Fin 72 => j.val) hj
      fin_cases j <;> simp [unitRegs] at hjval <;> omega
    rw [show b.regs (rowRegs i) = a.regs (rowRegs i) from
      embedState_register_frame unitRegs unitStacks a v _ hne,har]
    have h68 : rowRegs i ≠ 68 := by intro h; rw [h] at hval; omega
    have h69 : rowRegs i ≠ 69 := by intro h; rw [h] at hval; omega
    simp [readRegs,h68,h69]

def allowance (W D B Q : Nat) :=
  29*W+36+MeasuredPolynomialAccumulation.allowance W D B Q

/-- Runtime signed accumulation from an actual width archive and
signed register. No precomputed unit record is present in the input. -/
theorem command_eval (W D B : Nat) (z : Int) (p q : Poly) (d : Data)
    (hbase : MeasuredPolynomialProduct.ready q (view d) p)
    (hz : z.natAbs = 1) (hs : d.regs 71 = decide (z < 0))
    (hw : d.stacks 52 = List.replicate W true)
    (h53 : d.stacks 53 = []) (h54 : d.stacks 54 = [])
    (h65 : d.regs 65 = false) (h66 : d.regs 66 = true) (h67 : d.regs 67 = false)
    (hp : KeysWithin (BoundedKey W D) p) (hn : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W D) q)
    (hm : coefficientMass p+coefficientMass q ≤ 2^B) :
    ∃ n e next, Eval command n d e ∧ n ≤ allowance W D B q.length ∧
      MeasuredPolynomialProduct.ready q next (add p (MeasuredPolynomialAccumulation.scaled z q)) ∧
      view e = RecordPrograms.state PairReplay.outer next false true false (d.stacks 51) [] ∧
      e.stacks 52 = d.stacks 52 ∧ e.stacks 53 = [] ∧ e.stacks 54 = [] := by
  have h46 : d.stacks 46 = [] := hbase.2.2.2.1
  have h47 : d.stacks 47 = [] := hbase.2.2.2.2.1
  obtain ⟨n,b,hb,hnb,hb46,hframe,hr,hb52,hb53,hb54⟩ :=
    prepare_eval W z d hz hs hw h53 h54 h46 h47
  let w := (MeasuredPolynomialFold.encodeTerm (MeasuredPolynomialAccumulation.unit W z)).reverse
  have hproj : view b = RecordPrograms.state PairReplay.outer (view d)
      false true false (d.stacks 51) w := by
    apply congrArg₂ StructuredProgram.State.mk
    · change (view b).regs = (RecordPrograms.state PairReplay.outer (view d)
          false true false (d.stacks 51) w).regs
      rw [hr]
      funext i
      by_cases h1 : i = 65
      · subst i
        exact h65.trans (RecordPrograms.state_tag PairReplay.outer (view d)
          false true false (d.stacks 51) w).symm
      · by_cases h2 : i = 66
        · subst i
          exact h66.trans (RecordPrograms.state_present PairReplay.outer (view d)
            false true false (d.stacks 51) w).symm
        · by_cases h3 : i = 67
          · subst i
            exact h67.trans (RecordPrograms.state_found PairReplay.outer (view d)
              false true false (d.stacks 51) w).symm
          · exact (RecordPrograms.state_register_frame PairReplay.outer (view d)
              false true false (d.stacks 51) w i h1 h2 h3).symm
    · funext i
      change (view b).stacks i = (RecordPrograms.state PairReplay.outer (view d)
        false true false (d.stacks 51) w).stacks i
      by_cases hi : i = 46
      · subst i
        exact hb46.trans (RecordPrograms.state_payload PairReplay.outer (view d)
          false true false (d.stacks 51) w).symm
      · rw [hframe i hi]
        by_cases h51 : i = 51
        · subst i
          exact (RecordPrograms.state_source PairReplay.outer (view d)
            false true false (d.stacks 51) w).symm
        · exact (RecordPrograms.state_stack_frame PairReplay.outer (view d)
            false true false (d.stacks 51) w i h51 hi).symm
  obtain ⟨m,next,hmn,hnext,hrow⟩ :=
    MeasuredPolynomialAccumulation.command_eval W D B z p q (view d)
      hbase hz hp hn hq hm (d.stacks 51)
  rw [← hproj] at hrow
  let out := RecordPrograms.state PairReplay.outer next false true false (d.stacks 51) []
  let e := embedState rowRegs rowStacks b out
  have he := eval_liftCommand_from_state MeasuredPolynomialAccumulation.command 46 0
    rowRegs rowStacks b rowRegs_inj rowStacks_inj hrow
  have hf (i : Fin 55) (hi : 52 ≤ i.val) : e.stacks i = b.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hh := congrArg (fun j : Fin 55 => j.val) hj
    change j.val = i.val at hh
    omega
  refine ⟨n+(m+1),e,next,?_,?_,hnext,?_,
    (hf 52 (by decide)).trans hb52,(hf 53 (by decide)).trans hb53,
    (hf 54 (by decide)).trans hb54⟩
  · have h := hb.seq he
    exact h
  · unfold allowance
    omega
  · exact projectState_embed rowRegs rowStacks b out rowRegs_inj rowStacks_inj

#print axioms prepare_eval
#print axioms command_eval
end GIR.Complexity.SignedAccumulationRuntime
