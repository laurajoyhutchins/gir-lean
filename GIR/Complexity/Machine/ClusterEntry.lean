import GIR.Complexity.Machine.ClusterUnitArchive
import GIR.Complexity.Machine.ClusterLifecycleBoundary

/-! Physical initialization of an empty allocated cluster workspace.
The width archive is live input. No serialized polynomial is assumed. -/
namespace GIR.Complexity.ClusterEntry
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open ClusterProducerReset (Data Code core)
open ClusterProductRouting (prodView accView)

def markers : List (Fin 110) := [0,10,36,49,65,91]
def pushMarkers : List (Fin 110) → Code
  | [] => .base .skip
  | i::is => .seq (RecordPrograms.atom (.push i 71)) (pushMarkers is)

theorem pushMarkers_eval (is : List (Fin 110)) (d : Data)
    (hn : is.Nodup) (hz : d.regs 71 = false)
    (he : ∀ i ∈ is, d.stacks i = []) :
    ∃ a, Eval (pushMarkers is) is.length d a ∧ a.regs = d.regs ∧
      ∀ i, a.stacks i = if i ∈ is then [false] else d.stacks i := by
  induction is generalizing d with
  | nil => exact ⟨d,.base (.skip _),rfl,by simp⟩
  | cons j js ih =>
    have h := List.nodup_cons.mp hn
    let b := (StructuredProgram.Atom.push j (71 : Fin 145)).eval d
    have hb : Eval (RecordPrograms.atom (.push j 71)) 1 d b := .base (.atom _ _)
    have hbs : b.stacks = Function.update d.stacks j [false] := by
      funext i
      by_cases hi : i = j <;> simp [b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hi,hz,he j (by simp)]
    have hbr : b.regs = d.regs := rfl
    obtain ⟨a,ha,har,has⟩ := ih b h.2 (hbr ▸ hz) (by
      intro i hi
      have hij : i ≠ j := by intro e; subst i; exact h.1 hi
      rw [hbs,Function.update_of_ne hij]
      exact he i (List.mem_cons_of_mem _ hi))
    refine ⟨a,?_,har.trans hbr,?_⟩
    · rw [List.length_cons,Nat.add_comm]; exact hb.seq ha
    · intro i
      rw [has,hbs]
      by_cases hi : i ∈ js
      · simp [hi]
      · by_cases hj : i = j <;> simp [hi,hj]

def controls : Code := .seq (RecordPrograms.atom (.set 65 false))
  (.seq (RecordPrograms.atom (.set 66 true))
    (.seq (RecordPrograms.atom (.set 67 false)) (RecordPrograms.atom (.set 71 false))))

theorem controls_eval (d : Data) :
    ∃ a, Eval controls 4 d a ∧ a.stacks = d.stacks ∧
      a.regs 65 = false ∧ a.regs 66 = true ∧ a.regs 67 = false ∧ a.regs 71 = false := by
  let b := (StructuredProgram.Atom.set (65 : Fin 145) false).eval d
  let c := (StructuredProgram.Atom.set (66 : Fin 145) true).eval b
  let v := (StructuredProgram.Atom.set (67 : Fin 145) false).eval c
  let a := (StructuredProgram.Atom.set (71 : Fin 145) false).eval v
  refine ⟨a,(Eval.base (.atom _ d)).seq ((Eval.base (.atom _ b)).seq
    ((Eval.base (.atom _ c)).seq (Eval.base (.atom _ v)))),rfl,?_,?_,?_,?_⟩ <;>
    simp [a,v,c,b,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]

def command : Code := .seq ClusterUnitArchive.command
  (.seq controls (.seq (pushMarkers markers) ClusterProducerReset.reset))
def allowance (W : Nat) := 105*W+182

def stackLayout (W : Nat) (i : Fin 110) : List Bool :=
  if i = 55 ∨ i = 109 then FactorListFold.encode (scalar W 1)
  else if i = 52 then List.replicate W true
  else if i ∈ markers ∨ i = 104 then [false] else []

theorem unit_length_le (W : Nat) : (FactorListFold.encode (scalar W 1)).length ≤ 8*W+13 := by
  rw [← ClusterUnitArchive.unit_archive_eq]
  simp only [List.length_cons,List.length_append,Encoding.length_frame,List.length_nil,Nat.zero_add]
  have h := ClusterUnitArchive.payload_length_le W
  omega

theorem layout_eval (W : Nat) (d : Data)
    (hw : d.stacks 52 = List.replicate W true)
    (he : ∀ i : Fin 110, i ≠ 52 → d.stacks i = []) :
    ∃ t e, Eval command t d e ∧ t ≤ allowance W ∧
      e.stacks = stackLayout W ∧ e.regs 65 = false ∧ e.regs 66 = true ∧
      e.regs 67 = false ∧ e.regs 71 = false := by
  obtain ⟨n,a,ha,hn,ha109,has,_⟩ := ClusterUnitArchive.command_eval W d hw
    (he 53 (by decide)) (he 54 (by decide)) (he 107 (by decide)) (he 109 (by decide))
  obtain ⟨b,hb,hbs,h65,h66,h67,h71⟩ := controls_eval a
  obtain ⟨c,hc,hcr,hcs⟩ := pushMarkers_eval markers b (by decide) h71 (by
    intro i hi
    rw [hbs,has i (by intro h; subst i; exact (by decide : (109 : Fin 110) ∉ markers) hi)]
    exact he i (by intro h; subst i; exact (by decide : (52 : Fin 110) ∉ markers) hi))
  have h55 : c.stacks 55 = [] := by rw [hcs]; simp [markers,hbs,has,he]
  have h108 : c.stacks 108 = [] := by rw [hcs]; simp [markers,hbs,has,he]
  have h104 : c.stacks 104 = [] := by rw [hcs]; simp [markers,hbs,has,he]
  have h109 : c.stacks 109 = FactorListFold.encode (scalar W 1) := by
    rw [hcs]; simpa [markers,hbs] using ha109
  obtain ⟨e,hr,he55,he104,hframe,hpos,hreg⟩ := ClusterProducerReset.reset_eval c h55 h108
  refine ⟨_,e,ha.seq (hb.seq (hc.seq hr)),?_,?_,?_,?_,?_,hpos⟩
  · rw [h104,h109]
    have hlen := unit_length_le W
    unfold ClusterUnitArchive.allowance at hn
    change n+ (4+(6+(2*0+7*(FactorListFold.encode (scalar W 1)).length+11))) ≤ 105*W+182
    omega
  · funext i
    by_cases hi55 : i = 55
    · subst i; simpa [stackLayout,h109] using he55
    by_cases hi104 : i = 104
    · subst i; simpa [stackLayout,markers] using he104
    rw [hframe i hi55 hi104,hcs,hbs]
    by_cases hi109 : i = 109
    · subst i; simpa [stackLayout,markers] using ha109
    rw [has i hi109]
    by_cases hi52 : i = 52
    · subst i; simp [stackLayout,markers,hw]
    by_cases hm : i ∈ markers
    · simp [stackLayout,hi55,hi104,hi109,hi52,hm]
    · simp [stackLayout,hi55,hi104,hi109,hi52,hm,he i hi52]
  · rw [hreg 65 (by decide) (by decide) (by decide),hcr,h65]
  · rw [hreg 66 (by decide) (by decide) (by decide),hcr,h66]
  · rw [hreg 67 (by decide) (by decide) (by decide),hcr,h67]

/-- A layout cell not allocated to a live archive or terminator is empty. -/
theorem layout_empty (W : Nat) (i : Fin 110)
    (h55 : i.val ≠ 55) (h109 : i.val ≠ 109) (h52 : i.val ≠ 52)
    (h0 : i.val ≠ 0) (h10 : i.val ≠ 10) (h36 : i.val ≠ 36)
    (h49 : i.val ≠ 49) (h65 : i.val ≠ 65) (h91 : i.val ≠ 91) (h104 : i.val ≠ 104) :
    stackLayout W i = [] := by
  simp [stackLayout,markers,Fin.ext_iff,h55,h109,h52,h0,h10,h36,h49,h65,h91,h104]

/-- The initialized physical layout satisfies the actual arithmetic
invariants, including the empty sum and unit producer. -/
theorem layout_boundary (W M : Nat) (e : Data) (hs : e.stacks = stackLayout W)
    (h65 : e.regs 65 = false) (h66 : e.regs 66 = true)
    (h67 : e.regs 67 = false) (h71 : e.regs 71 = false) :
    ClusterLifecycle.boundary W M [] e := by
  have hprod : FactorListFold.relation (prodView (core e)) ([],scalar W 1) := by
    refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    · change e.stacks 55 = _
      rw [hs]
      simp [stackLayout,FactorListFold.encode,ProductFactorStep.records_eq]
    · change e.stacks 65 = _; rw [hs]; rfl
    · intro i hi hi0 hi10
      change e.stacks ⟨55+i.val,by omega⟩ = []
      rw [hs]
      have h0 : i.val ≠ 0 := by intro h; apply hi0; exact Fin.ext h
      have h10 : i.val ≠ 10 := by intro h; apply hi10; exact Fin.ext h
      apply layout_empty <;> simp <;> omega
    · change e.stacks 91 = _; rw [hs]; rfl
    · intro i hi hi24 hi35 hi36
      change e.stacks ⟨55+i.val,by omega⟩ = []
      rw [hs]
      have h36 : i.val ≠ 36 := by intro h; apply hi36; exact Fin.ext h
      apply layout_empty <;> simp <;> omega
    · change e.stacks 90 = _; rw [hs]; rfl
    · change e.stacks 79 = _; rw [hs]; rfl
    · change e.stacks 101 = _; rw [hs]; rfl
    · change e.stacks 102 = _; rw [hs]; rfl
    · change e.stacks 103 = _; rw [hs]; rfl
    · change e.stacks 104 = _; rw [hs]; rfl
    · change e.stacks 105 = _; rw [hs]; rfl
    · change e.stacks 106 = _; rw [hs]; rfl
  have hacc : MeasuredPolynomialProduct.ready [] (SignedAccumulationRuntime.view (accView (core e))) [] := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · change e.stacks 0 = _; rw [hs]; rfl
    · change e.stacks 10 = _; rw [hs]; rfl
    · intro i hi hi0 hi10
      change e.stacks ⟨i.val,by omega⟩ = []
      rw [hs]
      have h0 : i.val ≠ 0 := by intro h; apply hi0; exact Fin.ext h
      have h10 : i.val ≠ 10 := by intro h; apply hi10; exact Fin.ext h
      apply layout_empty <;> simp <;> omega
    · change e.stacks 36 = _; rw [hs]; rfl
    · intro i hi hi24 hi35 hi36
      change e.stacks ⟨i.val,by omega⟩ = []
      rw [hs]
      have h36 : i.val ≠ 36 := by intro h; apply hi36; exact Fin.ext h
      apply layout_empty <;> simp <;> omega
    · change e.stacks 35 = _; rw [hs]; rfl
    · change e.stacks 24 = _; rw [hs]; rfl
    · change e.stacks 46 = _; rw [hs]; rfl
    · change e.stacks 47 = _; rw [hs]; rfl
    · change e.stacks 48 = _; rw [hs]; rfl
    · change e.stacks 49 = _; rw [hs]; rfl
    · change e.stacks 50 = _; rw [hs]; rfl
  refine ⟨⟨hprod,⟨[],hacc,?_⟩,?_,?_,?_,?_,?_,h65,h66,h67,h71,?_⟩,?_⟩
  · rw [hs]; change 1 ≤ FactorListFold.archiveAllowance M
    unfold FactorListFold.archiveAllowance; omega
  all_goals rw [hs]; rfl

theorem command_eval (W M : Nat) (d : Data)
    (hw : d.stacks 52 = List.replicate W true)
    (he : ∀ i : Fin 110, i ≠ 52 → d.stacks i = []) :
    ∃ t e, Eval command t d e ∧ t ≤ allowance W ∧ ClusterLifecycle.boundary W M [] e := by
  obtain ⟨t,e,ht,hcost,hs,h65,h66,h67,h71⟩ := layout_eval W d hw he
  exact ⟨t,e,ht,hcost,layout_boundary W M e hs h65 h66 h67 h71⟩

#print axioms command_eval
#print axioms layout_eval
end GIR.Complexity.ClusterEntry
