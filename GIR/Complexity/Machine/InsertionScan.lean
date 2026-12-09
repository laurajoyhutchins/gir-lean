import GIR.Complexity.Machine.InsertionRecordIterator
import GIR.Complexity.Machine.InsertionTerminal

/-! P07 scan bridge. Preserve all high insertion ports while the
qualified first-match iterator operates on its existing low ports.
The exhausted iterator consumes the false terminator; seed it again
with two actual instructions, only on a miss. -/
namespace GIR.Complexity.InsertionScan
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open InsertionCoefficientRouting (Data Code)
open InsertionRecordIterator (search records retained invariant cost)

def regs : Fin 16 → Fin 32 := Fin.castAdd 16
def stackMap : Fin 12 → Fin 24 := Fin.castAdd 12
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 16 16
theorem stacks_inj : Function.Injective stackMap := Fin.castAdd_injective 12 12
def view (d : Data) := projectState regs stackMap d
def scan : Code := liftCommand InsertionRecordIterator.command 0 0 regs stackMap
def seed : Code := .seq (RecordPrograms.atom (.set 29 false))
  (RecordPrograms.atom (.push 0 29))
def restore : Code := .ite 4 (.base .skip) seed
def command : Code := .seq scan restore

theorem seed_eval (d : Data) (h0 : d.stacks 0 = []) :
    ∃ e : Data, Eval seed 2 d e ∧
      e.stacks = Function.update d.stacks 0 [false] ∧
      (∀ i : Fin 32, i ≠ 29 → e.regs i = d.regs i) := by
  let a := (StructuredProgram.Atom.set (29 : Fin 32) false).eval d
  let e := (StructuredProgram.Atom.push (0 : Fin 24) (29 : Fin 32)).eval a
  refine ⟨e,(Eval.base (StructuredProgram.Eval.atom _ d)).seq
    (Eval.base (StructuredProgram.Eval.atom _ a)),?_,?_⟩
  · simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,h0]
  · intro i hi
    simp [e,a,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,hi]

def suffix (hit : Option (Int × Poly)) : Poly :=
  match hit with
  | none => []
  | some (_,rest) => rest

theorem restore_eval (d : Data) (hit : Option (Int × Poly))
    (hf : d.regs 4 = hit.isSome) (h0 : d.stacks 0 = InsertionRecordIterator.residual hit []) :
    ∃ t e, Eval restore t d e ∧ t ≤ 3 ∧
      e.stacks 0 = encodeRecords (records (suffix hit)) ∧
      (∀ i : Fin 24, i ≠ 0 → e.stacks i = d.stacks i) ∧
      (∀ i : Fin 32, i ≠ 29 → e.regs i = d.regs i) := by
  cases hit with
  | none =>
    have hfalse : d.regs 4 = false := hf
    have hempty : d.stacks 0 = [] := h0
    obtain ⟨e,he,hs,hr⟩ := seed_eval d hempty
    refine ⟨3,e,.ite_false hfalse he,by decide,?_,?_,hr⟩
    · rw [hs,Function.update_self]
      rfl
    · intro i hi
      rw [hs,Function.update_of_ne hi]
  | some pair =>
    rcases pair with ⟨v,rest⟩
    have htrue : d.regs 4 = true := hf
    refine ⟨1,d,.ite_true htrue (.base (.skip d)),by decide,?_,?_,?_⟩
    · simpa [InsertionRecordIterator.residual,suffix] using h0
    · intros; rfl
    · intros; rfl

/-- Exact search result on the large insertion workspace, with high
ports framed. On both terminal paths the unread suffix is a valid
encoded polynomial, not a consumed list terminator. -/
theorem command_eval (k : Exponent) (H : Nat) (p : Poly) (d : Data)
    (hi : invariant k H (view d))
    (hp : ∀ term ∈ p, (termWords binaryNat term).magnitude.length ≤ H)
    (h0 : d.stacks 0 = encodeRecords (records p))
    (h1 : d.stacks 1 = [])
    (h10 : d.stacks 10 = encodeRecords [])
    (h4 : d.stacks 4 = []) :
    let result := search k [] p
    ∃ t out, Eval command t d out ∧
      t ≤ 7+RecordPrograms.budget (cost k H) (records p) ∧
      out.regs 4 = result.2.isSome ∧
      out.stacks 0 = encodeRecords (records (suffix result.2)) ∧
      out.stacks 10 = encodeRecords (records result.1) ∧
      retained k result.2 (view out) ∧
      (∀ i : Fin 24, 12 ≤ i.val → out.stacks i = d.stacks i) ∧
      (∀ i : Fin 32, 16 ≤ i.val → i ≠ 29 → out.regs i = d.regs i) ∧
      out.stacks 7 = (InsertionKeyMachine.keyPayload k).reverse := by
  dsimp only
  let a := view d
  have hstart : RecordPrograms.state InsertionRecordIterator.ports a
      (a.regs 0) (a.regs 1) (a.regs 4) (encodeRecords (records p)++[]) [] = a := by
    apply RecordPrograms.state_eq_self
    · rfl
    · rfl
    · rfl
    · change d.stacks 0 = encodeRecords (records p) ++ []
      rw [List.append_nil]
      exact h0
    · exact h1
  obtain ⟨n,b,hn,hcost,hbi,hf,hb0,hb10,hret⟩ :=
    InsertionRecordIterator.exact_execution k H p a hi hp h10 h4 []
      (a.regs 0) (a.regs 1) (a.regs 4)
  rw [hstart] at hn
  let z := embedState regs stackMap d b
  have hz := eval_liftCommand_from_state InsertionRecordIterator.command 0 0
    regs stackMap d regs_inj stacks_inj hn
  have hz4 : z.regs 4 = (search k [] p).2.isSome :=
    (embedState_register regs stackMap d b regs_inj 4).trans hf
  have hz0 : z.stacks 0 = InsertionRecordIterator.residual (search k [] p).2 [] :=
    (embedState_stack regs stackMap d b stacks_inj 0).trans hb0
  obtain ⟨m,out,hm,hmb,ho0,hos,hor⟩ := restore_eval z (search k [] p).2 hz4 hz0
  have hview : view z = b := projectState_embed regs stackMap d b regs_inj stacks_inj
  refine ⟨n+1+m,out,hz.seq hm,by omega,?_,ho0,?_,?_,?_,?_,?_⟩
  · exact (hor 4 (by decide)).trans hz4
  · exact (hos 10 (by decide)).trans
      ((embedState_stack regs stackMap d b stacks_inj 10).trans hb10)
  · cases hh : (search k [] p).2 with
    | none =>
      rw [hh] at hret
      change out.stacks 4 = []
      exact (hos 4 (by decide)).trans
        ((embedState_stack regs stackMap d b stacks_inj 4).trans hret)
    | some pair =>
      rcases pair with ⟨v,rest⟩
      rw [hh] at hret
      change out.stacks 4 = _ ∧ out.regs 12 = _
      exact ⟨(hos 4 (by decide)).trans
        ((embedState_stack regs stackMap d b stacks_inj 4).trans hret.1),
        (hor 12 (by decide)).trans
        ((embedState_register regs stackMap d b regs_inj 12).trans hret.2)⟩
  · intro i hi'
    have hne : i ≠ 0 := by intro h; rw [h] at hi'; omega
    apply (hos i hne).trans
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    change j.val = i.val at hv
    omega
  · intro i hi' h29
    apply (hor i h29).trans
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    change j.val = i.val at hv
    omega

  · exact (hos 7 (by decide)).trans
      ((embedState_stack regs stackMap d b stacks_inj 7).trans hbi.2.2.2.2.2.1)

#print axioms seed_eval
#print axioms restore_eval
#print axioms command_eval
end GIR.Complexity.InsertionScan
