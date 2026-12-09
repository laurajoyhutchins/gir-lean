import GIR.Complexity.Machine.TermPairProduct
import GIR.Complexity.Machine.TermHeaderMachine

/-! P08: split two physical reversed term records directly into the
disjoint key and coefficient operand ports. Reuse the qualified header
parser; no semantic term decoding occurs in the command. -/
namespace GIR.Complexity.TermPairInput
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open TermPairProduct (Data Code)

def headerRegs (right : Bool) : Fin 16 → Fin 30 :=
  if right then ![0,1,2,3,4,5,6,7,8,9,10,11,25,12,13,14]
  else ![0,1,2,3,4,5,6,7,8,9,10,11,24,12,13,14]

def headerStacks (right : Bool) : Fin 12 → Fin 21 :=
  if right then ![20,0,9,10,14,1,2,3,4,5,6,7]
  else ![20,11,8,10,13,0,1,2,3,4,5,6]

theorem regs_inj (right : Bool) : Function.Injective (headerRegs right) := by
  cases right <;> decide

theorem stacks_inj (right : Bool) : Function.Injective (headerStacks right) := by
  cases right <;> decide

def parse (right : Bool) : Code :=
  liftCommand TermHeaderMachine.command 1 2 (headerRegs right) (headerStacks right)

/-- One lifted parser, with exact physical frame outside the four
active stacks and the four active registers. -/
theorem parse_eval (right : Bool) (w : TermWords) (d : Data)
    (hp : d.stacks (headerStacks right 1) = w.payload.reverse)
    (h2 : d.stacks (headerStacks right 2) = [])
    (h3 : d.stacks (headerStacks right 3) = [])
    (h4 : d.stacks (headerStacks right 4) = []) :
    ∃ e, Eval (parse right) (3*w.payload.length+9*w.magnitude.length+12) d e ∧
      e.regs (headerRegs right 12) = w.negative ∧
      e.stacks (headerStacks right 1) = [] ∧
      e.stacks (headerStacks right 2) = encodeRecords w.coordinates ∧
      e.stacks (headerStacks right 3) = [] ∧
      e.stacks (headerStacks right 4) = w.magnitude ∧
      (∀ i, i ≠ headerStacks right 1 → i ≠ headerStacks right 2 →
        i ≠ headerStacks right 3 → i ≠ headerStacks right 4 →
        e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ headerRegs right 0 → i ≠ headerRegs right 1 →
        i ≠ headerRegs right 2 → i ≠ headerRegs right 12 →
        e.regs i = d.regs i) := by
  let a := projectState (headerRegs right) (headerStacks right) d
  obtain ⟨b,hb,hs,hb1,hb2,hb3,hb4,hframe,hreg⟩ :=
    TermHeaderMachine.command_eval w a hp h2 h3 h4
  let e := embedState (headerRegs right) (headerStacks right) d b
  have he := eval_liftCommand_from_state TermHeaderMachine.command 1 2
    (headerRegs right) (headerStacks right) d (regs_inj right) (stacks_inj right) hb
  have hst (i : Fin 12) : e.stacks (headerStacks right i) = b.stacks i :=
    embedState_stack (headerRegs right) (headerStacks right) d b (stacks_inj right) i
  have hsr (i : Fin 16) : e.regs (headerRegs right i) = b.regs i :=
    embedState_register (headerRegs right) (headerStacks right) d b (regs_inj right) i
  refine ⟨e,by simpa [parse,Nat.add_assoc] using he,
    (hsr 12).trans hs,(hst 1).trans hb1,(hst 2).trans hb2,
    (hst 3).trans hb3,(hst 4).trans hb4,?_,?_⟩
  · intro i h1 h2' h3' h4'
    by_cases hi : ∃ j : Fin 12, headerStacks right j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [hst]
      apply hframe
      · intro h; exact h1 (congrArg (headerStacks right) h)
      · intro h; exact h2' (congrArg (headerStacks right) h)
      · intro h; exact h3' (congrArg (headerStacks right) h)
      · intro h; exact h4' (congrArg (headerStacks right) h)
    · exact embedState_stack_frame (headerRegs right) (headerStacks right) d b i hi
  · intro i h0 h1 h2' h12
    by_cases hi : ∃ j : Fin 16, headerRegs right j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [hsr]
      apply hreg
      · intro h; exact h0 (congrArg (headerRegs right) h)
      · intro h; exact h1 (congrArg (headerRegs right) h)
      · intro h; exact h2' (congrArg (headerRegs right) h)
      · intro h; exact h12 (congrArg (headerRegs right) h)
    · exact embedState_register_frame (headerRegs right) (headerStacks right) d b i hi

/-! Specialize the symbolic finite port maps once. The pair composition
then checks only concrete Fin inequalities, not large vector reductions
at each use of the parser frame. -/
private theorem parse_left_eval (w : TermWords) (d : Data)
    (hp : d.stacks 11 = w.payload.reverse)
    (h2 : d.stacks 8 = []) (h3 : d.stacks 10 = []) (h4 : d.stacks 13 = []) :
    ∃ e, Eval (parse false) (3*w.payload.length+9*w.magnitude.length+12) d e ∧
      e.regs 24 = w.negative ∧ e.stacks 11 = [] ∧
      e.stacks 8 = encodeRecords w.coordinates ∧ e.stacks 10 = [] ∧
      e.stacks 13 = w.magnitude ∧
      (∀ i, i ≠ 11 → i ≠ 8 → i ≠ 10 → i ≠ 13 →
        e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 24 →
        e.regs i = d.regs i) :=
  parse_eval false w d hp h2 h3 h4

private theorem parse_right_eval (w : TermWords) (d : Data)
    (hp : d.stacks 0 = w.payload.reverse)
    (h2 : d.stacks 9 = []) (h3 : d.stacks 10 = []) (h4 : d.stacks 14 = []) :
    ∃ e, Eval (parse true) (3*w.payload.length+9*w.magnitude.length+12) d e ∧
      e.regs 25 = w.negative ∧ e.stacks 0 = [] ∧
      e.stacks 9 = encodeRecords w.coordinates ∧ e.stacks 10 = [] ∧
      e.stacks 14 = w.magnitude ∧
      (∀ i, i ≠ 0 → i ≠ 9 → i ≠ 10 → i ≠ 14 →
        e.stacks i = d.stacks i) ∧
      (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 25 →
        e.regs i = d.regs i) :=
  parse_eval true w d hp h2 h3 h4

def command : Code := .seq (parse false) (parse true)

/-- The input records occupy ports 11 and 0 temporarily; both are
consumed before arithmetic. The accumulator at 12 is preserved.
The four output fields occupy precisely the TermPairProduct inputs. -/
theorem command_eval (left right : TermWords) (d : Data)
    (hl : d.stacks 11 = left.payload.reverse)
    (hr : d.stacks 0 = right.payload.reverse)
    (hclean : ∀ i : Fin 21, i ≠ 0 → i ≠ 11 → i ≠ 12 → d.stacks i = []) :
    ∃ e, Eval command
      (3*(left.payload.length+right.payload.length)+
        9*(left.magnitude.length+right.magnitude.length)+24) d e ∧
      e.stacks 8 = encodeRecords left.coordinates ∧
      e.stacks 9 = encodeRecords right.coordinates ∧
      e.stacks 13 = left.magnitude ∧ e.stacks 14 = right.magnitude ∧
      e.regs 24 = left.negative ∧ e.regs 25 = right.negative ∧
      e.stacks 12 = d.stacks 12 ∧
      (∀ i : Fin 21, i ≠ 8 → i ≠ 9 → i ≠ 12 → i ≠ 13 → i ≠ 14 →
        e.stacks i = []) := by
  obtain ⟨a,ha,has,ha11,ha8,ha10,ha13,haf,har⟩ :=
    parse_left_eval left d hl (hclean 8 (by decide) (by decide) (by decide))
      (hclean 10 (by decide) (by decide) (by decide))
      (hclean 13 (by decide) (by decide) (by decide))
  have ha0 : a.stacks 0 = right.payload.reverse :=
    (haf 0 (by decide) (by decide) (by decide) (by decide)).trans hr
  have ha9 : a.stacks 9 = [] :=
    (haf 9 (by decide) (by decide) (by decide) (by decide)).trans
      (hclean 9 (by decide) (by decide) (by decide))
  have ha14 : a.stacks 14 = [] :=
    (haf 14 (by decide) (by decide) (by decide) (by decide)).trans
      (hclean 14 (by decide) (by decide) (by decide))
  obtain ⟨e,he,hes,he0,he9,he10,he14,hef,her⟩ :=
    parse_right_eval right a ha0 ha9 ha10 ha14
  refine ⟨e,?_,?_,he9,?_,he14,?_,hes,?_,?_⟩
  · have hcost : (3*left.payload.length+9*left.magnitude.length+12)+
        (3*right.payload.length+9*right.magnitude.length+12) =
        3*(left.payload.length+right.payload.length)+
        9*(left.magnitude.length+right.magnitude.length)+24 := by omega
    rw [← hcost]
    exact ha.seq he
  · exact (hef 8 (by decide) (by decide) (by decide) (by decide)).trans ha8
  · exact (hef 13 (by decide) (by decide) (by decide) (by decide)).trans ha13
  · exact (her 24 (by decide) (by decide) (by decide) (by decide)).trans has
  · exact (hef 12 (by decide) (by decide) (by decide) (by decide)).trans
      (haf 12 (by decide) (by decide) (by decide) (by decide))
  · intro i h8 h9 h12 h13 h14
    by_cases h0 : i = 0
    · subst i; exact he0
    by_cases h10 : i = 10
    · subst i; exact he10
    have he' := hef i h0 h9 h10 h14
    rw [he']
    by_cases h11 : i = 11
    · subst i; exact ha11
    exact (haf i h11 h8 h10 h13).trans (hclean i h0 h11 h12)

open TermPairProduct (keyState coefficientState)

def product : Code := .seq command TermPairProduct.command

/-- Mathematical identification of the physical xor-and-nonzero sign
with the signed integer product. No sign computation is added to code. -/
theorem productSign (c v : Int) :
    ((decide (c < 0) : Bool).xor (decide (v < 0)) &&
      decide (c.natAbs*v.natAbs ≠ 0)) = decide (c*v < 0) := by
  by_cases hc : c < 0 <;> by_cases hv : v < 0
  · have hn : ¬ c*v < 0 := not_lt.mpr
      (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc) (le_of_lt hv))
    simp [hc,hv,hn]
  · by_cases hz : v = 0
    · subst v
      simp
    · have hp : 0 < v := by omega
      have hn : c*v < 0 := mul_neg_of_neg_of_pos hc hp
      have hne : c.natAbs*v.natAbs ≠ 0 := by
        rw [← Int.natAbs_mul]
        intro h
        have hzero := Int.natAbs_eq_zero.mp h
        omega
      simp [hc,hv,hn,hne]
  · by_cases hz : c = 0
    · subst c
      simp
    · have hp : 0 < c := by omega
      have hn : c*v < 0 := mul_neg_of_pos_of_neg hp hv
      have hne : c.natAbs*v.natAbs ≠ 0 := by
        rw [← Int.natAbs_mul]
        intro h
        have hzero := Int.natAbs_eq_zero.mp h
        omega
      simp [hc,hv,hn,hne]
  · have hn : ¬ c*v < 0 := not_lt.mpr
      (mul_nonneg (by omega) (by omega))
    simp [hc,hv,hn]

/-- Two actual reversed canonical term records, with initialized empty
accumulator and workspace, suffice to obtain the exact product fields.
The outer record parser, input preservation across pairs, and insertion
remain separate measured operations. -/
theorem product_eval (H W : Nat) (xs ys : List Nat) (c v : Int)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data)
    (hl : d.stacks 11 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 0 = (termWords binaryNat (ys,v)).payload.reverse)
    (hacc : d.stacks 12 = encodeRecords [])
    (hclean : ∀ i : Fin 21, i ≠ 0 → i ≠ 11 → i ≠ 12 → d.stacks i = []) :
    ∃ n e, Eval product n d e ∧
      n ≤ 3*((termWords binaryNat (xs,c)).payload.length+
        (termWords binaryNat (ys,v)).payload.length)+
        9*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length)+24+
        CoordinateVectorResources.allowance H W+
        TermPairProduct.coefficientBudget (binaryNat c.natAbs).length (binaryNat v.natAbs).length ∧
      e.stacks 0 = InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys) ∧
      e.stacks 15 = binaryNat (c*v).natAbs ∧ e.regs 26 = decide (c*v < 0) ∧
      e.stacks 8 = [] ∧ e.stacks 9 = [] ∧ e.stacks 12 = [] := by
  obtain ⟨a,ha,ha8,ha9,ha13,ha14,ha24,ha25,ha12,haf⟩ :=
    command_eval (termWords binaryNat (xs,c)) (termWords binaryNat (ys,v)) d hl hr hclean
  have hready : CoordinateVectorLoop.ready (keyState a) := by
    refine ⟨?_,?_,?_⟩
    · intro i
      fin_cases i <;> exact haf _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haf 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haf 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcoeff : ProducerCoefficientMachine.ready (coefficientState a) := by
    intro i hi
    have hval : 15 ≤ (TermPairProduct.coeffStacks i).val := by
      change 15 ≤ 13+i.val
      omega
    apply haf
    all_goals
      intro h
      rw [h] at hval
      omega
  have hl' : (keyState a).stacks 8 = encodeRecords (xs.map binaryNat) ++ [] := by
    change a.stacks 8 = _
    simpa [termWords] using ha8
  have hr' : (keyState a).stacks 9 = encodeRecords (ys.map binaryNat) ++ [] := by
    change a.stacks 9 = _
    simpa [termWords] using ha9
  have hacc' : (keyState a).stacks 12 = encodeRecords [] := ha12.trans hacc
  obtain ⟨t,e,he,ht,h0,h8,h9,h12,hs,hsg⟩ :=
    TermPairProduct.command_eval H W xs ys hlen hw hx hy a [] [] hl' hr' hacc' hready hcoeff
  have hc : (coefficientState a).stacks 0 = binaryNat c.natAbs := ha13
  have hv : (coefficientState a).stacks 1 = binaryNat v.natAbs := ha14
  have hsc : (coefficientState a).regs 8 = decide (c < 0) := ha24
  have hsv : (coefficientState a).regs 9 = decide (v < 0) := ha25
  rw [hc,hv] at ht hs hsg
  rw [hsc,hsv,BatchRecordModel.binaryNat_toNat,BatchRecordModel.binaryNat_toNat] at hsg
  refine ⟨_,e,ha.seq he,?_,h0,?_,hsg.trans (productSign c v),h8,h9,h12⟩
  · change _ ≤ 3*((termWords binaryNat (xs,c)).payload.length+
        (termWords binaryNat (ys,v)).payload.length)+
        9*((termWords binaryNat (xs,c)).magnitude.length+
          (termWords binaryNat (ys,v)).magnitude.length)+24+
        CoordinateVectorResources.allowance H W+
        TermPairProduct.coefficientBudget (binaryNat c.natAbs).length (binaryNat v.natAbs).length
    omega
  · change (coefficientState e).stacks 2 = _
    rw [hs,Function.update_self,BatchRecordModel.binaryNat_toNat,BatchRecordModel.binaryNat_toNat,← Int.natAbs_mul]

#print axioms productSign
#print axioms product_eval
#print axioms parse_eval
#print axioms parse_left_eval
#print axioms parse_right_eval
#print axioms command_eval
end GIR.Complexity.TermPairInput
