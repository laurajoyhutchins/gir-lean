import GIR.Complexity.Machine.FramedPolynomialRow

/-! Final row callback: run the actual inner row, clear the physical
left archive, and return the outer iterator's empty payload and controls.
The right archive and canonical accumulated polynomial remain live. -/
namespace GIR.Complexity.MeasuredPolynomialProduct
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BatchVolumeArithmetic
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

/-- The uniform product allowance counts every outer parser, replay,
inner pair, cleanup and guard. Width parameters bound the operands;
the accumulator's coefficient bound comes from the full input mass. -/
def pairAllowance (H W C D E B : Nat) : Nat :=
  PairReplay.allowance H W C B
    (BatchVolumeArithmetic.termPayload W (upperExponent (D+E)+1) (B+1))
    (1+(2*(H+2)+2)*W) ((D+E+1)^W)
    (TermProductPreparation.inputWidth H W C)

def productAllowance (H W C D E B P Q : Nat) : Nat :=
  3+(6*TermProductPreparation.inputWidth H W C+
    rowAllowance (TermProductPreparation.inputWidth H W C)
      (pairAllowance H W C D E B) Q+7)*P

theorem outer_contract (H W C D E B : Nat) (p q : Poly)
    (hp : KeysWithin (BoundedKey W D) p)
    (hq : KeysWithin (BoundedKey W E) q)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hinput : ∀ t ∈ p++q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^C) :
    OrderedPolynomialFold.PrefixContract PairReplay.outer row encodeTerm (rowStep q)
      (ready q) (fun _ => rowAllowance (TermProductPreparation.inputWidth H W C)
        (pairAllowance H W C D E B) q.length) p [] := by
  intro done t rest hsplit base tail hbase
  have ht : t ∈ p := by rw [hsplit]; simp
  obtain ⟨hlen,hx,hc⟩ := hinput t (List.mem_append.mpr (Or.inl ht))
  let A := TermProductPreparation.inputWidth H W C
  let L := BatchVolumeArithmetic.termPayload W (upperExponent (D+E)+1) (B+1)
  let K := 1+(2*(H+2)+2)*W
  let N := (D+E+1)^W
  have hA : (encodeTerm t).length ≤ A :=
    TermProductPreparation.inputWidth_le H W C t.1 t.2 (Nat.le_of_eq hlen) hx hc
  have hu : ∀ v ∈ q, t.1.length = v.1.length ∧
      (∀ y ∈ v.1, y ≤ 2^H) ∧ v.2.natAbs ≤ 2^C ∧
      (t.2*v.2).natAbs ≤ 2^B ∧
      (InsertionKeyMachine.keyPayload (List.zipWith (·+·) t.1 v.1)).length ≤ K := by
    intro v hv
    obtain ⟨hvl,hvy,hvc⟩ := hinput v (List.mem_append.mpr (Or.inr hv))
    have hlen' := hlen.trans hvl.symm
    refine ⟨hlen',hvy,hvc,?_,?_⟩
    · rw [Int.natAbs_mul]
      exact (Nat.mul_le_mul (storedCoefficient_le_mass p t.1 t.2 ht)
        (storedCoefficient_le_mass q v.1 v.2 hv)).trans hm
    · exact TermProductPreparation.productKeyWidth_le H W t.1 v.1 hlen'
        (Nat.le_of_eq hlen) hx hvy
  have hwidth : ∀ v ∈ q, (encodeTerm v).length ≤ A := by
    intro v hv
    obtain ⟨hvl,hvy,hvc⟩ := hinput v (List.mem_append.mpr (Or.inr hv))
    exact TermProductPreparation.inputWidth_le H W C v.1 v.2 (Nat.le_of_eq hvl) hvy hvc
  have hpre : ∀ pre v suffix, q = pre++v::suffix →
      (∀ x ∈ pre.foldl (pairStep t) (mul done q), x.2.natAbs ≤ 2^B) ∧
      (∀ x ∈ pre.foldl (pairStep t) (mul done q), (encodeTerm x).length ≤ L) ∧
      (pre.foldl (pairStep t) (mul done q)).length ≤ N := by
    intro pre v suffix hs
    rw [hsplit] at hp hm
    exact PrefixAdmission.ordered_prefix_bounds W D E B done rest t q hp hq hm pre v suffix hs
  change ready q base (mul done q) at hbase
  exact row_eval H W C B L K N A t q (mul done q) base hbase tail
    (Nat.le_of_eq hlen) hx hc hA hu hwidth hpre

/-- Complete actual polynomial multiplication on the two serialized
inputs. The right archive is preserved; the left cursor is consumed.
There is no abstract arithmetic callback or unbounded prefix premise. -/
theorem command_eval (H W C D E B : Nat) (p q : Poly) (base : Data)
    (hbase : ready q base [])
    (hp : KeysWithin (BoundedKey W D) p)
    (hq : KeysWithin (BoundedKey W E) q)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hinput : ∀ t ∈ p++q, t.1.length = W ∧
      (∀ x ∈ t.1, x ≤ 2^H) ∧ t.2.natAbs ≤ 2^C)
    (v pr f : Bool) :
    ∃ n next, n ≤ productAllowance H W C D E B p.length q.length ∧
      ready q next (mul p q) ∧
      Eval command n
        (RecordPrograms.state PairReplay.outer base v pr f (encodeRecords (p.map encodeTerm)) [])
        (RecordPrograms.state PairReplay.outer next false true false [] []) ∧
      (RecordPrograms.state PairReplay.outer next false true false [] []).stacks 0 =
        encodeRecords (InsertionRecordIterator.records (mul p q)) := by
  let A := TermProductPreparation.inputWidth H W C
  let R := rowAllowance A (pairAllowance H W C D E B) q.length
  have h := outer_contract H W C D E B p q hp hq hm hinput
  obtain ⟨n,next,hn,hr,he⟩ :=
    OrderedPolynomialFold.iterate_eval PairReplay.outer row encodeTerm (rowStep q)
      (ready q) (fun _ => R) p [] h [] base hbase v pr f
  rw [List.append_nil] at he
  have hwidth : ∀ t ∈ p, (encodeTerm t).length ≤ A := by
    intro t ht
    obtain ⟨hlen,hx,hc⟩ := hinput t (List.mem_append.mpr (Or.inl ht))
    exact TermProductPreparation.inputWidth_le H W C t.1 t.2 (Nat.le_of_eq hlen) hx hc
  have hb := MeasuredPolynomialFold.budget_le encodeTerm (fun _ : Term => R) p A R
    hwidth (by intros; rfl)
  change ready q next (mul p q) at hr
  refine ⟨n,next,?_,hr,he,?_⟩
  · change n ≤ 3+(6*A+R+7)*p.length
    omega
  · exact (RecordPrograms.state_stack_frame PairReplay.outer next false true false [] []
      0 (by decide) (by decide)).trans hr.1.1

#print axioms outer_contract
#print axioms command_eval
end GIR.Complexity.MeasuredPolynomialProduct
