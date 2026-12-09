import GIR.Complexity.Machine.ProducerLocalCheckBridge

/-! Close the actual check command, including initialization and the
terminal record marker. The row-domain bound is finite and explicit. -/
namespace GIR.Complexity.ProducerLocalCheckLoop
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl ProducerLocalCheckSpec

structure InputReady (xs : List Bool) (rs : List CheckRow) (eta gamma : List Nat)
    (d : Data) : Prop where
  rows : d.stacks 11 = archive rs
  eta : d.stacks 13 = radixWords eta
  gamma : d.stacks 14 = radixWords gamma
  assignment : d.stacks 3 = xs
  payload : d.stacks 12 = []
  workspace : ∀ i : Fin 15, i.val < 11 → i ≠ 3 → d.stacks i = []

def finiteRowBudget (xs : List Bool) (rs : List CheckRow) (es gs : List Nat) : Nat :=
  (rs.flatMap fun r => es.flatMap fun e => gs.map fun g => rowCost xs r e g).foldl max 0

private theorem le_foldMax (xs : List Nat) (a : Nat) (h : a ∈ xs) (z : Nat) :
    a ≤ xs.foldl max z := by
  induction xs generalizing z with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.foldl_cons]
    rcases h with rfl|h
    · have hh (ys : List Nat) (n : Nat) : n ≤ ys.foldl max n := by
        induction ys generalizing n with
        | nil => exact Nat.le_refl _
        | cons y ys ih =>
          exact Nat.le_trans (Nat.le_max_left _ _) (ih (max n y))
      exact Nat.le_trans (Nat.le_max_right _ _) (hh xs (max z a))
    · exact ih h (max z x)

theorem rowCost_le_budget (xs : List Bool) (rs : List CheckRow) (es gs : List Nat)
    (r : CheckRow) (e g : Nat) (hr : r ∈ rs) (he : e ∈ es) (hg : g ∈ gs) :
    rowCost xs r e g ≤ finiteRowBudget xs rs es gs := by
  apply le_foldMax
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨g,hg,rfl⟩⟩⟩

/-- This is the measured execution of the whole check scan, not an
assumed callback. The finite maximum is a proof-side allowance only;
the machine never computes it. -/
theorem command_eval (xs : List Bool) (rs : List CheckRow) (eta gamma : List Nat) (d : Data)
    (he : eta.length = rs.length) (hg : gamma.length = rs.length)
    (valid : ∀ r ∈ rs, (∀ j ∈ r.leftIds, j < xs.length) ∧
      (∀ j ∈ r.rightIds, j < xs.length))
    (h : InputReady xs rs eta gamma d) :
    ∃ t e, t ≤ rs.length*(finiteRowBudget xs rs eta gamma+1)+4 ∧
      Eval command t d e ∧ e.regs 11 = allPass xs rs eta gamma ∧
      e.stacks 3 = xs ∧ e.stacks 11 = [] ∧ e.stacks 13 = [] ∧ e.stacks 14 = [] := by
  let a := (StructuredProgram.Atom.set (s:=15) (11 : Fin 16) true).eval d
  let b := (StructuredProgram.Atom.peek (11 : Fin 15) (15 : Fin 16) 14).eval a
  have ha : Eval (atom (.set 11 true)) 1 d a := .base (.atom _ _)
  have hb : Eval peek 1 a b := .base (.atom _ _)
  have hst (i : Fin 15) : b.stacks i = d.stacks i := rfl
  have hflag : b.regs 11 = true := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,Function.update_same,Function.update_noteq]
  have hguard : b.regs 15 = !rs.isEmpty := by
    cases rs with
    | nil =>
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,readRegs,h.rows,archive,Encoding.encodeList]
    | cons r rs =>
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,readRegs,h.rows,archive,fields,
        ProducerLocalCheckSpec.CheckRow.fields,Encoding.encodeList]
  have ready : LoopReady xs rs eta gamma true b :=
    ⟨(hst 11).trans h.rows,(hst 13).trans h.eta,(hst 14).trans h.gamma,
      (hst 3).trans h.assignment,(hst 12).trans h.payload,
      fun i hi hj => (hst i).trans (h.workspace i hi hj),hflag,hguard⟩
  have hc := rowContract_of_bound xs (finiteRowBudget xs rs eta gamma) rs eta gamma
    (fun r hr e he g hg => rowCost_le_budget xs rs eta gamma r e g hr he hg)
  obtain ⟨u,m,hu,hm,hend⟩ := loop_eval xs (finiteRowBudget xs rs eta gamma)
    rs eta gamma true b hc he hg valid ready
  let e := (StructuredProgram.Atom.pop (11 : Fin 15) (13 : Fin 16) 14).eval m
  have he' : Eval (atom (.pop 11 13 14)) 1 m e := .base (.atom _ _)
  have hlast : m.stacks 11 = [false] := hend.rows
  have ef (i : Fin 15) (hi : i ≠ 11) : e.stacks i = m.stacks i := by
    simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]
  refine ⟨1+(1+(u+(1+0))),e,by omega,ha.seq (hb.seq (hm.seq (he'.seq (.base (.skip _))))),?_,?_,?_,?_,?_⟩
  · have hreg : e.regs 11 = m.regs 11 := by
      simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,readRegs]
    simpa using hreg.trans hend.accepted_eq
  · exact (ef 3 (by decide)).trans hend.assignment
  · simp (config := {zetaDelta := true}) [StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hlast]
  · exact (ef 13 (by decide)).trans hend.eta
  · exact (ef 14 (by decide)).trans hend.gamma

#print axioms command_eval
end GIR.Complexity.ProducerLocalCheckLoop
