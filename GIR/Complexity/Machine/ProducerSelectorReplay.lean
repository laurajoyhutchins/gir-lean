import GIR.Complexity.Machine.ProducerSelectorArchiveRow

/-! Replay of the retained unfiltered row stream at each cluster.
The physical selector archive is generated once per cluster, not once
per assignment. The original stream, live axis and binary color are
preserved. No selected check-row archive is an entry assumption. -/
namespace GIR.Complexity.ProducerSelectorReplay
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open GIR.Geography
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open ProducerControl (radixWord seqs copyWord copyWordResult copyWord_eval copyWord_output copyWord_stack_frame)

abbrev Data := State 19 21
abbrev Code := Cmd 19 21

def regs : Fin 19 → Fin 19 := id
def stacks : Fin 20 → Fin 21 := Fin.castAdd 1
theorem stacks_inj : Function.Injective stacks := Fin.castAdd_injective 20 1

def work : List (Fin 21) :=
  [0,1,2,3,4,5,6,7,8,10,11,13,14,15,16,17,18,19]
def clearWork : Code := ProducerFieldLoader.clearMany 15 16 work
def ports : ProducerControl.Ports 19 21 := ⟨15,16,17,18,0,1,2⟩
def copySource : Code := copyWord ports 20 17 18
def construct : Code := liftCommand ProducerSelectorArchive.command 17 14 regs stacks
def command : Code := .seq clearWork (.seq copySource construct)

structure Ready (p : Prepared) (axis color : Nat) (d : Data) : Prop where
  source : d.stacks 20 = ProducerSelectorArchive.source p
  axisWord : d.stacks 9 = radixWord axis
  colorWord : d.stacks 12 = (binaryNat color).reverse

def allowance (p : Prepared) (axis color : Nat) (d : Data) : Nat :=
  (work.map fun i => 2*(d.stacks i).length+3).sum+
    (7*(ProducerSelectorArchive.source p).length+5)+
    ProducerSelectorArchive.scanCost axis color (ProducerSelectorArchive.inputs p)+5

theorem command_eval (p : Prepared) (axis color : Nat) (d : Data)
    (valid : ∀ bu ∈ ProducerSelectorArchive.inputs p, ProducerSelectorArchive.Admitted axis bu.1 bu.2)
    (h : Ready p axis color d) :
    ∃ t e, t ≤ allowance p axis color d ∧ Eval command t d e ∧
      e.stacks 14 = ProducerLocalCheckSpec.archive p axis color ∧
      e.stacks 9 = d.stacks 9 ∧ e.stacks 12 = d.stacks 12 ∧ e.stacks 20 = d.stacks 20 ∧
      e.stacks 17 = [] ∧
      (∀ i ∈ ProducerSelectorArchive.work, e.stacks (stacks i) = []) := by
  obtain ⟨u,a,ha,hu,af,_⟩ := ProducerFieldLoader.clearMany_eval 15 16 work d
  have az (i : Fin 21) (hi : i ∈ work) : a.stacks i = [] := by
    rw [af,ProducerFieldLoader.clearManyStacks_apply,if_pos hi]
  have ar (i : Fin 21) (hi : i ∉ work) : a.stacks i = d.stacks i := by
    rw [af,ProducerFieldLoader.clearManyStacks_apply,if_neg hi]
  let b := copyWordResult ports 20 17 a
  have hb := copyWord_eval ports 20 17 18 (by decide) (by decide) (by decide) (by decide) a (az 18 (by decide))
  have b17 : b.stacks 17 = ProducerSelectorArchive.source p := by
    change (copyWordResult ports 20 17 a).stacks 17 = _
    rw [copyWord_output,ar 20 (by decide),h.source,az 17 (by decide),List.append_nil]
  have bf (i : Fin 21) (hi : i ≠ 17) : b.stacks i = a.stacks i :=
    copyWord_stack_frame ports 20 17 i a hi
  have hready : ProducerSelectorArchive.Input axis color (ProducerSelectorArchive.inputs p)
      (projectState regs stacks b) := by
    constructor
    · exact b17
    · exact (bf 9 (by decide)).trans ((ar 9 (by decide)).trans h.axisWord)
    · exact (bf 12 (by decide)).trans ((ar 12 (by decide)).trans h.colorWord)
    · exact (bf 14 (by decide)).trans (az 14 (by decide))
    · intro i hi
      have hwork : stacks i ∈ work := by
        fin_cases i <;> simp_all [ProducerSelectorArchive.work,work,stacks]
      have hne : stacks i ≠ 17 := by
        fin_cases i <;> simp_all [ProducerSelectorArchive.work,stacks]
      exact (bf _ hne).trans (az _ hwork)
  obtain ⟨v,z,hv,hz,z14,z9,z12,z17,zw⟩ :=
    ProducerSelectorArchive.prepared_command_eval p axis color (projectState regs stacks b) valid hready
  let e := embedState regs stacks b z
  have he := eval_liftCommand_from_state ProducerSelectorArchive.command 17 14 regs stacks b
    Function.injective_id stacks_inj hz
  have es (i : Fin 20) : e.stacks (stacks i) = z.stacks i :=
    embedState_stack regs stacks b z stacks_inj i
  have e20 : e.stacks 20 = b.stacks 20 := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hj' : (stacks j).val < 20 := j.isLt
    rw [hj] at hj'
    omega
  have hc : a.stacks 20 = ProducerSelectorArchive.source p :=
    (ar 20 (by decide)).trans h.source
  refine ⟨_,e,?_,ha.seq (hb.seq he),(es 14).trans z14,
    (es 9).trans (z9.trans h.axisWord.symm),(es 12).trans (z12.trans h.colorWord.symm),
    e20.trans ((bf 20 (by decide)).trans (ar 20 (by decide))),
    (es 17).trans z17,?_⟩
  · unfold allowance
    rw [hc]
    omega
  · intro i hi
    exact (es i).trans (zw i hi)

#print axioms command_eval
end GIR.Complexity.ProducerSelectorReplay
