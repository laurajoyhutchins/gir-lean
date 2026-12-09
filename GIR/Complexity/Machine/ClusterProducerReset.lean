import GIR.Complexity.Machine.FactorListFold
import GIR.Complexity.Machine.ClusterProductRouting

/-! Reuse the same fixed factor-fold workspace after each assignment.
The previous product has been consumed by ClusterProductRouting. The
scalar archive on port 109 is loaded once by beginCluster; it is copied
without destroying it, rather than supplied anew by the host.
The old right-factor archive is erased and physically reseeded with
the empty-list terminator. All charges are actual stack transitions. -/
namespace GIR.Complexity.ClusterProducerReset
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open ClusterProductRouting (accView prodView consumed)

abbrev Data := StructuredProgram.State 145 110
abbrev Code := Cmd 145 110

def coreRegs : Fin 145 → Fin 145 := id
def coreStacks : Fin 109 → Fin 110 := Fin.castAdd 1
theorem coreRegs_inj : Function.Injective coreRegs := fun _ _ h => h
theorem coreStacks_inj : Function.Injective coreStacks := Fin.castAdd_injective 109 1
def core (d : Data) : ClusterProductRouting.Data := projectState coreRegs coreStacks d

def clearArchive : Code := .call (StackRoutines.clearProgram 104 143 144)
def setFalse : Code := RecordPrograms.atom (.set 143 false)
def seedArchive : Code := RecordPrograms.atom (.push 104 143)
def restoreUnit : Code := .call (StackRoutines.copyProgram 109 55 108 143 144)
def setPositive : Code := RecordPrograms.atom (.set 71 false)
def reset : Code :=
  .seq clearArchive (.seq setFalse (.seq seedArchive (.seq restoreUnit setPositive)))

/-- Output 55 is the consumed producer product; stack 104 is its
obsolete right-factor archive. The scalar archive and the cluster
accumulator are preserved. Reset of the sign register is explicit. -/
theorem reset_eval (d : Data) (h55 : d.stacks 55 = []) (h108 : d.stacks 108 = []) :
    ∃ e, Eval reset (2*(d.stacks 104).length+7*(d.stacks 109).length+11) d e ∧
      e.stacks 55 = d.stacks 109 ∧ e.stacks 104 = [false] ∧
      (∀ i : Fin 110, i ≠ 55 → i ≠ 104 → e.stacks i = d.stacks i) ∧
      e.regs 71 = false ∧
      (∀ i : Fin 145, i ≠ 71 → i ≠ 143 → i ≠ 144 → e.regs i = d.regs i) := by
  let a : Data := ⟨readRegs d.regs 143 144 none,StackRoutines.clearStacks 104 d.stacks⟩
  let b := (StructuredProgram.Atom.set (143 : Fin 145) false).eval a
  let c := (StructuredProgram.Atom.push (104 : Fin 110) 143).eval b
  let v : Data := ⟨readRegs c.regs 143 144 none,StackRoutines.copyStacks 109 55 c.stacks⟩
  let e := (StructuredProgram.Atom.set (71 : Fin 145) false).eval v
  have ha : Eval clearArchive (2*(d.stacks 104).length+3) d a :=
    .call _ (ListRegisterProgram.clear_run 104 143 144 d.regs d.stacks)
  have hb : Eval setFalse 1 a b := .base (.atom _ _)
  have hc : Eval seedArchive 1 b c := .base (.atom _ _)
  have hcs : c.stacks = Function.update d.stacks 104 [false] := by
    funext i
    by_cases hi : i = 104 <;>
      simp [c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,StackRoutines.clearStacks,hi]
  have hcr (i : Fin 145) (h143 : i ≠ 143) (h144 : i ≠ 144) :
      c.regs i = d.regs i := by
    simpa [c,b,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h143] using
      (StackRoutines.readRegs_frame d.regs 143 144 i none h143 h144)
  have hc108 : c.stacks 108 = [] := by rw [hcs]; simpa using h108
  have hc109 : c.stacks 109 = d.stacks 109 := by rw [hcs]; simp
  have hc55 : c.stacks 55 = [] := by rw [hcs]; simpa using h55
  have hv : Eval restoreUnit (7*(c.stacks 109).length+5) c v :=
    .call _ (ListRegisterProgram.copy_run 109 55 108 143 144
      (by decide) (by decide) (by decide) (by decide) c.regs c.stacks hc108)
  have he : Eval setPositive 1 v e := .base (.atom _ _)
  have hes : e.stacks = Function.update (Function.update d.stacks 104 [false])
      55 (d.stacks 109) := by
    have h : e.stacks = v.stacks := by rfl
    rw [h]
    change Function.update c.stacks 55 (c.stacks 109++c.stacks 55) = _
    rw [hc109,hc55,List.append_nil,hcs]
  rw [hc109] at hv
  refine ⟨e,?_,?_,?_,?_,?_,?_⟩
  · have ht := ha.seq (hb.seq (hc.seq (hv.seq he)))
    rw [show 2*(d.stacks 104).length+7*(d.stacks 109).length+11 =
      (2*(d.stacks 104).length+3)+(1+(1+((7*(d.stacks 109).length+5)+1))) by omega]
    exact ht
  · rw [hes]; simp
  · rw [hes]; simp
  · intro i hi hj
    rw [hes]
    simp [hi,hj]
  · simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr]
  · intro i h71 h143 h144
    have h : e.regs i = v.regs i := by
      simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,h71]
    rw [h]
    exact (StackRoutines.readRegs_frame c.regs 143 144 i none h143 h144).trans
      (hcr i h143 h144)

/-- The relation depends on the actual sparse output and right archive,
not on a host-computed reset state. Every other insertion invariant is
inherited from the preceding complete factor fold. -/
theorem ready_from_frame (W : Nat) (old p : Poly) (before after : FactorListFold.Data)
    (hb : FactorListFold.relation before (old,p))
    (h0 : after.stacks 0 = FactorListFold.encode (scalar W 1))
    (h49 : after.stacks 49 = [false])
    (hf : ∀ i : Fin 53, i ≠ 0 → i ≠ 49 → i ≠ 52 →
      after.stacks i = before.stacks i) :
    FactorListFold.relation after ([],scalar W 1) := by
  rcases hb with ⟨⟨⟨_,h10,hlo,h36,hhi⟩,h35,h24,h46,h47,h48,_,h50⟩,h51⟩
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [ProductFactorStep.records_eq]
    exact h0
  · exact (hf 10 (by decide) (by decide) (by decide)).trans h10
  · intro i hi hi0 hi10
    change after.stacks ⟨i.val,by omega⟩ = []
    apply Eq.trans (hf ⟨i.val,by omega⟩
      (by intro h; apply hi0; exact Fin.ext (congrArg (fun j : Fin 53 => j.val) h))
      (by intro h; have hh := congrArg Fin.val h; simp at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; simp at hh; omega))
    exact hlo i hi hi0 hi10
  · exact (hf 36 (by decide) (by decide) (by decide)).trans h36
  · intro i hi hi24 hi35 hi36
    change after.stacks ⟨i.val,by omega⟩ = []
    apply Eq.trans (hf ⟨i.val,by omega⟩
      (by intro h; have hh := congrArg Fin.val h; simp at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; simp at hh; omega)
      (by intro h; have hh := congrArg Fin.val h; simp at hh; omega))
    exact hhi i hi hi24 hi35 hi36
  · exact (hf 35 (by decide) (by decide) (by decide)).trans h35
  · exact (hf 24 (by decide) (by decide) (by decide)).trans h24
  · exact (hf 46 (by decide) (by decide) (by decide)).trans h46
  · exact (hf 47 (by decide) (by decide) (by decide)).trans h47
  · exact (hf 48 (by decide) (by decide) (by decide)).trans h48
  · exact h49
  · exact (hf 50 (by decide) (by decide) (by decide)).trans h50
  · exact (hf 51 (by decide) (by decide) (by decide)).trans h51

/-- The actual post-assignment producer can be reused. Its output was
consumed by the preceding command and its factor-list cursor is empty.
The existing physical width/accumulator state is untouched by reset. -/
theorem ready_reset (W : Nat) (old p : Poly) (before : FactorListFold.Data)
    (d : Data) (hb : FactorListFold.relation before (old,p))
    (hprod : prodView (core d) = consumed
      (RecordPrograms.state FactorListFold.ports before false true false [] []))
    (hunit : d.stacks 109 = FactorListFold.encode (scalar W 1))
    (h55 : d.stacks 55 = []) (h108 : d.stacks 108 = []) :
    ∃ n e, Eval reset n d e ∧
      n = 2*(d.stacks 104).length+7*(d.stacks 109).length+11 ∧
      FactorListFold.relation (prodView (core e)) ([],scalar W 1) ∧
      (prodView (core e)).stacks 52 = [] ∧
      (accView (core e)).stacks = (accView (core d)).stacks ∧
      (accView (core e)).regs 71 = false ∧
      (∀ i : Fin 72, i ≠ 71 → (accView (core e)).regs i = (accView (core d)).regs i) ∧
      e.stacks 108 = [] ∧ e.stacks 109 = d.stacks 109 := by
  obtain ⟨e,he,he55,he104,hf,hs,hr⟩ := reset_eval d h55 h108
  have h0 : (prodView (core e)).stacks 0 = FactorListFold.encode (scalar W 1) :=
    he55.trans hunit
  have h49 : (prodView (core e)).stacks 49 = [false] := he104
  have hprodF (i : Fin 53) (hi0 : i ≠ 0) (hi49 : i ≠ 49) :
      (prodView (core e)).stacks i = (prodView (core d)).stacks i := by
    change e.stacks ⟨55+i.val,by omega⟩ = d.stacks ⟨55+i.val,by omega⟩
    apply hf
    · intro h; apply hi0; apply Fin.ext
      have hh := congrArg Fin.val h
      change 55+i.val = 55 at hh
      omega
    · intro h; apply hi49; apply Fin.ext
      have hh := congrArg Fin.val h
      change 55+i.val = 104 at hh
      omega
  have hbefore (i : Fin 53) (hi0 : i ≠ 0) (hi49 : i ≠ 49) (hi52 : i ≠ 52) :
      (prodView (core e)).stacks i = before.stacks i := by
    rw [hprodF i hi0 hi49,hprod]
    change Function.update (RecordPrograms.state FactorListFold.ports before false true false [] []).stacks 0 [] i = _
    rw [Function.update_of_ne hi0]
    by_cases hi46 : i = 46
    · subst i
      exact (RecordPrograms.state_payload FactorListFold.ports before false true false [] []).trans
        hb.1.2.2.2.1.symm
    · exact RecordPrograms.state_stack_frame FactorListFold.ports before false true false [] []
        i hi52 hi46
  have hsource : (prodView (core e)).stacks 52 = [] := by
    rw [hprodF 52 (by decide) (by decide),hprod]
    change Function.update (RecordPrograms.state FactorListFold.ports before false true false [] []).stacks 0 [] 52 = []
    rw [Function.update_of_ne (by decide : (52 : Fin 53) ≠ 0)]
    exact RecordPrograms.state_source FactorListFold.ports before false true false [] []
  refine ⟨_,e,he,rfl,ready_from_frame W old p before _ hb h0 h49 hbefore,hsource,?_,hs,?_,
    (hf 108 (by decide) (by decide)).trans h108,hf 109 (by decide) (by decide)⟩
  · funext i
    change e.stacks ⟨i.val,by omega⟩ = d.stacks ⟨i.val,by omega⟩
    apply hf <;> intro h <;> have hh := congrArg Fin.val h <;> simp at hh <;> omega
  · intro i hi
    change e.regs ⟨i.val,by omega⟩ = d.regs ⟨i.val,by omega⟩
    apply hr
    · intro h; apply hi; exact Fin.ext (congrArg (fun j : Fin 145 => j.val) h)
    · intro h; have hh := congrArg Fin.val h; simp at hh; omega
    · intro h; have hh := congrArg Fin.val h; simp at hh; omega

#print axioms reset_eval
#print axioms ready_from_frame
#print axioms ready_reset
end GIR.Complexity.ClusterProducerReset
