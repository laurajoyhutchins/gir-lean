import GIR.Complexity.FramedPolynomialRow

/-! Final row callback: run the actual inner row, clear the physical
left archive, and return the outer iterator's empty payload and controls.
The right archive and canonical accumulated polynomial remain live. -/
namespace GIR.Complexity.MeasuredPolynomialProduct
open GIR.Counting
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (Term encodeTerm pairStep rowStep)
open PairReplay (Data Code)

def ready (q : Poly) (d : Data) (a : Poly) : Prop :=
  MeasuredPairInsertion.ready a (PairReplay.view d) ∧
    d.stacks 35 = [] ∧ d.stacks 24 = [] ∧ d.stacks 46 = [] ∧
    d.stacks 47 = [] ∧ d.stacks 48 = [] ∧
    d.stacks 49 = encodeRecords (q.map encodeTerm) ∧ d.stacks 50 = []

def clearLeft : Code := .call (StackRoutines.clearProgram 46 62 63)
def row : Code := .seq (PolynomialRowReplay.row PairReplay.replayPorts PairReplay.command) clearLeft
def command : Code := RecordPrograms.iterate PairReplay.outer row

theorem clearLeft_eval (d : Data) :
    ∃ e : Data, Eval clearLeft (2*(d.stacks 46).length+3) d e ∧
      e.stacks = Function.update d.stacks 46 [] ∧
      (∀ i : Fin 68, i ≠ 62 → i ≠ 63 → e.regs i = d.regs i) := by
  let e : Data := ⟨readRegs d.regs 62 63 none,StackRoutines.clearStacks 46 d.stacks⟩
  refine ⟨e,.call _ (ListRegisterProgram.clear_run 46 62 63 d.regs d.stacks),rfl,?_⟩
  intro i h62 h63
  simp [e,readRegs,h62,h63]

theorem outer_start (q : Poly) (a : Poly) (t : Term) (base : Data)
    (hb : ready q base a) (tail : List Bool) :
    InnerFoldContract.framedRelation t q tail
      (RecordPrograms.state PairReplay.outer base false true false tail (encodeTerm t).reverse) a ∧
    (RecordPrograms.state PairReplay.outer base false true false tail (encodeTerm t).reverse).stacks 48 = [] := by
  rcases hb with ⟨hp,h35,h24,_,h47,h48,h49,h50⟩
  let d := RecordPrograms.state PairReplay.outer base false true false tail (encodeTerm t).reverse
  have hs (i : Fin 52) (h51 : i ≠ 51) (h46 : i ≠ 46) :
      d.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame PairReplay.outer base false true false tail
      (encodeTerm t).reverse i h51 h46
  have hv : (PairReplay.view d).stacks = (PairReplay.view base).stacks := by
    funext i
    change d.stacks (PairReplay.stackMap i) = base.stacks (PairReplay.stackMap i)
    have hval : (PairReplay.stackMap i).val < 46 := i.isLt
    apply hs <;> intro h <;> rw [h] at hval <;> omega
  have hpd : MeasuredPairInsertion.ready a (PairReplay.view d) := by
    unfold MeasuredPairInsertion.ready at hp ⊢
    rw [hv]
    exact hp
  refine ⟨⟨⟨⟨hpd,(hs 35 (by decide) (by decide)).trans h35,?_,
    (hs 47 (by decide) (by decide)).trans h47⟩,
    (hs 24 (by decide) (by decide)).trans h24,
    (hs 49 (by decide) (by decide)).trans h49,
    (hs 50 (by decide) (by decide)).trans h50,True.intro⟩,?_,?_,?_,?_⟩,
    (hs 48 (by decide) (by decide)).trans h48⟩ <;>
    simp [d,RecordPrograms.state,PairReplay.outer]

def rowAllowance (A B Q : Nat) := 15+(20*A+B+21)*Q+2*A+3

theorem row_eval (H W C D L K N A : Nat) (t : Term) (q a : Poly)
    (base : Data) (hbase : ready q base a) (tail : List Bool)
    (hw : t.1.length ≤ W) (hx : ∀ x ∈ t.1, x ≤ 2^H)
    (hc : t.2.natAbs ≤ 2^C) (hA : (encodeTerm t).length ≤ A)
    (hu : ∀ u ∈ q, t.1.length = u.1.length ∧
      (∀ y ∈ u.1, y ≤ 2^H) ∧ u.2.natAbs ≤ 2^C ∧
      (t.2*u.2).natAbs ≤ 2^D ∧
      (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 u.1)).length ≤ K)
    (hwidth : ∀ u ∈ q, (encodeTerm u).length ≤ A)
    (ha : ∀ pre u rest, q = pre ++ u::rest →
      (∀ x ∈ pre.foldl (pairStep t) a, x.2.natAbs ≤ 2^D) ∧
      (∀ x ∈ pre.foldl (pairStep t) a, (encodeTerm x).length ≤ L) ∧
      (pre.foldl (pairStep t) a).length ≤ N) :
    ∃ n e, n ≤ rowAllowance A (PairReplay.allowance H W C D L K N A) q.length ∧
      ready q e (rowStep q a t) ∧
      Eval row n
        (RecordPrograms.state PairReplay.outer base false true false tail (encodeTerm t).reverse)
        (RecordPrograms.state PairReplay.outer e false true false tail []) := by
  let d := RecordPrograms.state PairReplay.outer base false true false tail (encodeTerm t).reverse
  obtain ⟨hd,hd48⟩ := outer_start q a t base hbase tail
  have hd24 : d.stacks 24 = [] := hd.1.2.1
  obtain ⟨n,next,hn,hnext,he⟩ :=
    InnerFoldContract.framed_row_eval H W C D L K N A t q a tail d hd
      hw hx hc hA hu ha (d.regs 62) (d.regs 63) (d.regs 64)
  have hself : RecordPrograms.state PairReplay.inner d (d.regs 62) (d.regs 63)
      (d.regs 64) [] [] = d :=
    RecordPrograms.state_eq_self PairReplay.inner d _ _ _ [] []
      rfl rfl rfl hd48 hd24
  rw [hself] at he
  let z := RecordPrograms.state PairReplay.inner next false true false [] []
  rcases hnext with ⟨⟨hr,_,h49,h50,_⟩,h51,h65,h66,h67⟩
  have hz := InnerFoldContract.state_ready t (rowStep q a t) next hr [] []
  have hz46 : z.stacks 46 = (encodeTerm t).reverse := hz.2.2.1
  have hst (i : Fin 52) (h48 : i ≠ 48) (h24 : i ≠ 24) :
      z.stacks i = next.stacks i :=
    RecordPrograms.state_stack_frame PairReplay.inner next false true false [] [] i h48 h24
  obtain ⟨e,hclear,hes,her⟩ := clearLeft_eval z
  have hv : (PairReplay.view e).stacks = (PairReplay.view z).stacks := by
    funext i
    change e.stacks (PairReplay.stackMap i) = z.stacks (PairReplay.stackMap i)
    rw [hes,Function.update_of_ne]
    intro hh
    have hval := congrArg (fun j : Fin 52 => j.val) hh
    change i.val = 46 at hval
    omega
  have hep : MeasuredPairInsertion.ready (rowStep q a t) (PairReplay.view e) := by
    have hp := hz.1
    unfold MeasuredPairInsertion.ready at hp ⊢
    rw [hv]
    exact hp
  have ef (i : Fin 52) (hi : i ≠ 46) : e.stacks i = z.stacks i := by
    rw [hes,Function.update_of_ne hi]
  have he46 : e.stacks 46 = [] := by simp [hes]
  have he51 : e.stacks 51 = tail :=
    (ef 51 (by decide)).trans ((hst 51 (by decide) (by decide)).trans h51)
  have he65 : e.regs 65 = false := by
    rw [her 65 (by decide) (by decide)]
    simpa [z,RecordPrograms.state,PairReplay.inner] using h65
  have he66 : e.regs 66 = true := by
    rw [her 66 (by decide) (by decide)]
    simpa [z,RecordPrograms.state,PairReplay.inner] using h66
  have he67 : e.regs 67 = false := by
    rw [her 67 (by decide) (by decide)]
    simpa [z,RecordPrograms.state,PairReplay.inner] using h67
  have hout : RecordPrograms.state PairReplay.outer e false true false tail [] = e :=
    RecordPrograms.state_eq_self PairReplay.outer e _ _ _ _ _ he65 he66 he67 he51 he46
  have hbound := PolynomialRowReplay.row_bound q
    (fun _ => PairReplay.allowance H W C D L K N A) A
    (PairReplay.allowance H W C D L K N A) hwidth (by intros; rfl)
  have hlen : (z.stacks 46).length ≤ A := by rw [hz46,List.length_reverse]; exact hA
  refine ⟨n+(2*(z.stacks 46).length+3),e,?_,?_,?_⟩
  · unfold rowAllowance
    omega
  · refine ⟨hep,(ef 35 (by decide)).trans hz.2.1,?_,he46,
      (ef 47 (by decide)).trans hz.2.2.2,?_,
      (ef 49 (by decide)).trans ((hst 49 (by decide) (by decide)).trans h49),
      (ef 50 (by decide)).trans ((hst 50 (by decide) (by decide)).trans h50)⟩
    · rw [ef 24 (by decide)]; simp [z,RecordPrograms.state,PairReplay.inner]
    · rw [ef 48 (by decide)]; simp [z,RecordPrograms.state,PairReplay.inner]
  · rw [hout]
    exact he.seq hclear

#print axioms clearLeft_eval
#print axioms outer_start
#print axioms row_eval
end GIR.Complexity.MeasuredPolynomialProduct
