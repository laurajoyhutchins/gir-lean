import GIR.Complexity.TermPairInput
import GIR.Complexity.TermProductReset

/-! Concrete pre-insertion callback: parse two serialized term payloads,
compute the canonical product, route it, and reset the product workspace.
No assumed insertion command occurs here. The eventual caller must
copy the row's preserved left record and supply the right record. -/
namespace GIR.Complexity.TermProductPreparation
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls
open scoped BigOperators
open TermProductRouting (Data Code productRegs productStacks keyPort magnitudePort signPort)

theorem regs_inj : Function.Injective productRegs := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 32+i.val = 32+j.val at hv
  omega

theorem stacks_inj : Function.Injective productStacks := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  change 24+i.val = 24+j.val at hv
  omega

def localState (d : Data) := projectState productRegs productStacks d
def compute : Code := liftCommand TermPairInput.product 11 0 productRegs productStacks
def command : Code := .seq compute (.seq TermProductRouting.command TermProductReset.command)

def computeBudget (H W : Nat) (xs ys : List Nat) (c v : Int) : Nat :=
  3*((termWords binaryNat (xs,c)).payload.length+
    (termWords binaryNat (ys,v)).payload.length)+
    9*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length)+25+
    CoordinateVectorResources.allowance H W+
    TermPairProduct.coefficientBudget (binaryNat c.natAbs).length (binaryNat v.natAbs).length

def routeBudget (xs ys : List Nat) (c v : Int) : Nat :=
  3*(InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).length+
    7*(binaryNat (c*v).natAbs).length+9

/-- A lifted real product machine preserves the entire insertion
workspace, including the query destinations, and routing scratch. -/
theorem compute_eval (H W : Nat) (xs ys : List Nat) (c v : Int)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse)
    (hacc : d.stacks 36 = [false])
    (hclean : ∀ i : Fin 46, 24 ≤ i.val → i.val < 45 →
      i ≠ 24 → i ≠ 35 → i ≠ 36 → d.stacks i = []) :
    ∃ t e, Eval compute t d e ∧ t ≤ computeBudget H W xs ys c v ∧
      e.stacks keyPort = InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys) ∧
      e.stacks magnitudePort = binaryNat (c*v).natAbs ∧
      e.regs signPort = decide (c*v < 0) ∧
      (∀ i : Fin 46, i.val < 24 ∨ i = 45 → e.stacks i = d.stacks i) ∧
      (∀ j : Fin 62, j.val < 32 → e.regs j = d.regs j) := by
  have hc : ∀ i : Fin 21, i ≠ 0 → i ≠ 11 → i ≠ 12 →
      (localState d).stacks i = [] := by
    intro i h0 h11 h12
    change d.stacks (productStacks i) = []
    have hval : (productStacks i).val = 24+i.val := rfl
    have hi := i.isLt
    apply hclean _ (by omega) (by omega)
    · intro h; rw [h] at hval; apply h0; apply Fin.ext; omega
    · intro h; rw [h] at hval; apply h11; apply Fin.ext; omega
    · intro h; rw [h] at hval; apply h12; apply Fin.ext; omega
  obtain ⟨n,a,ha,hn,hk,hm,hs,_,_,_⟩ :=
    TermPairInput.product_eval H W xs ys c v hlen hw hx hy (localState d) hl hr hacc hc
  let e := embedState productRegs productStacks d a
  have he := eval_liftCommand_from_state TermPairInput.product 11 0
    productRegs productStacks d regs_inj stacks_inj ha
  refine ⟨n+1,e,he,?_,?_,?_,?_,?_,?_⟩
  · unfold computeBudget
    omega
  · exact (embedState_stack productRegs productStacks d a stacks_inj 0).trans hk
  · exact (embedState_stack productRegs productStacks d a stacks_inj 15).trans hm
  · exact (embedState_register productRegs productStacks d a regs_inj 26).trans hs
  · intro i hi
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    change 24+j.val = i.val at hv
    have hj' := j.isLt
    rcases hi with hi | rfl <;> omega
  · intro i hi
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hv := congrArg Fin.val hj
    change 32+j.val = i.val at hv
    omega

/-- Actual parse/product/route/reset in one fixed command. The
telescoping resource inequality charges cleanup only for data removed.
The insertion query survives reset, and all other insertion stacks
are preserved. -/
theorem command_eval (H W : Nat) (xs ys : List Nat) (c v : Int)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse)
    (hacc : d.stacks 36 = [false])
    (hclean : ∀ i : Fin 46, 24 ≤ i.val → i ≠ 24 → i ≠ 35 →
      i ≠ 36 → d.stacks i = [])
    (h7 : d.stacks 7 = []) (h12 : d.stacks 12 = []) :
    ∃ t e, Eval command t d e ∧
      t+2*stackBits e.stacks ≤ 2*stackBits d.stacks+
        3*(computeBudget H W xs ys c v+routeBudget xs ys c v)+72 ∧
      e.stacks 7 = (InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).reverse ∧
      e.stacks 12 = binaryNat (c*v).natAbs ∧ e.regs 24 = decide (c*v < 0) ∧
      e.stacks 36 = [false] ∧
      (∀ i : Fin 46, 24 ≤ i.val → i ≠ 36 → e.stacks i = []) ∧
      (∀ i : Fin 46, i.val < 24 → i ≠ 7 → i ≠ 12 → e.stacks i = d.stacks i) := by
  obtain ⟨n,a,ha,hn,hk,hm,hs,hframe,hregs⟩ :=
    compute_eval H W xs ys c v hlen hw hx hy d hl hr hacc
      (fun i hi _ => hclean i hi)
  have ha7 : a.stacks 7 = [] := (hframe 7 (Or.inl (by decide))).trans h7
  have ha12 : a.stacks 12 = [] := (hframe 12 (Or.inl (by decide))).trans h12
  have ha45 : a.stacks 45 = [] := (hframe 45 (Or.inr rfl)).trans
    (hclean 45 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨b,hb,hb7,hb12,hb24,_,_,hbf⟩ :=
    TermProductRouting.command_eval a ha7 ha12 ha45
  rw [hk,hm] at hb
  rw [hk] at hb7
  rw [hm] at hb12
  rw [hs] at hb24
  change Eval TermProductRouting.command (routeBudget xs ys c v) a b at hb
  obtain ⟨m,e,he,hcost,he36,hempty,hef,her⟩ := TermProductReset.command_eval b
  have hab := ha.seq hb
  have htrace := compiled_halt_trace hab 24 7
  have hvol := trace_dataBits (compiled (.seq compute TermProductRouting.command) 24 7) htrace
  change stackBits b.stacks ≤ stackBits d.stacks+(n+routeBudget xs ys c v+1) at hvol
  -- Use the actual prefix bound; the extra compiled halt step is
  -- harmless, but account for its two units of potential explicitly.
  refine ⟨n+(routeBudget xs ys c v+m),e,ha.seq (hb.seq he),?_,?_,?_,?_,he36,hempty,?_⟩
  · omega
  · exact (hef 7 (by decide)).trans hb7
  · exact (hef 12 (by decide)).trans hb12
  · exact (her 24 (by decide)).trans hb24
  · intro i hi h7' h12'
    have hk' : i ≠ keyPort := by intro h; rw [h] at hi; change 24 < 24 at hi; omega
    exact (hef i hi).trans ((hbf i h7' h12' hk').trans (hframe i (Or.inl hi)))

/-- The initial volume exceeding the final volume can come only from
the two consumed input payloads. Unrelated storage is not charged. -/
theorem volume_le (d e : Fin 46 → List Bool)
    (h : ∀ i : Fin 46, i ≠ 24 → i ≠ 35 → (d i).length ≤ (e i).length) :
    stackBits d ≤ stackBits e + (d 24).length + (d 35).length := by
  have hpoint : ∀ i : Fin 46, (d i).length ≤ (e i).length +
      (if i = 24 then (d 24).length else 0) +
      (if i = 35 then (d 35).length else 0) := by
    intro i
    by_cases h24 : i = 24
    · subst i
      simp
    by_cases h35 : i = 35
    · subst i
      simp
    · simpa [h24,h35] using h i h24 h35
  unfold stackBits
  calc
    (∑ i : Fin 46, (d i).length) ≤ ∑ i : Fin 46, ((e i).length +
      (if i = 24 then (d 24).length else 0) +
      (if i = 35 then (d 35).length else 0)) := Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Cancel all preserved storage from the preparation potential.
In particular, the allowance is independent of the size of the
existing sparse accumulator or archived operands. -/
theorem preparationTime_le (d e : Fin 46 → List Bool) (t B : Nat)
    (ht : t+2*stackBits e ≤ 2*stackBits d+B)
    (h7 : d 7 = []) (h12 : d 12 = []) (hacc : d 36 = [false])
    (hclean : ∀ i : Fin 46, 24 ≤ i.val → i ≠ 24 → i ≠ 35 → i ≠ 36 → d i = [])
    (he36 : e 36 = [false])
    (hframe : ∀ i : Fin 46, i.val < 24 → i ≠ 7 → i ≠ 12 → e i = d i) :
    t ≤ 2*((d 24).length+(d 35).length)+B := by
  have hv := volume_le d e (by
    intro i h24 h35
    by_cases hi : i.val < 24
    · by_cases h : i = 7
      · subst i; simp [h7]
      by_cases h' : i = 12
      · subst i; simp [h12]
      rw [hframe i hi h h']
    · by_cases h : i = 36
      · subst i; simp [hacc,he36]
      simp [hclean i (by omega) h24 h35 h])
  omega

/-- A direct time bound on the actual reusable preparation command.
The two input payloads, and not any preserved accumulator, pay for
the possible decrease in the stack-volume potential. -/
def preparationBudget (H W : Nat) (xs ys : List Nat) (c v : Int) : Nat :=
  2*((termWords binaryNat (xs,c)).payload.length +
    (termWords binaryNat (ys,v)).payload.length) +
    3*(computeBudget H W xs ys c v+routeBudget xs ys c v)+72

theorem bounded_command_eval (H W : Nat) (xs ys : List Nat) (c v : Int)
    (hlen : xs.length = ys.length) (hw : xs.length ≤ W)
    (hx : ∀ x ∈ xs, x ≤ 2^H) (hy : ∀ y ∈ ys, y ≤ 2^H)
    (d : Data)
    (hl : d.stacks 35 = (termWords binaryNat (xs,c)).payload.reverse)
    (hr : d.stacks 24 = (termWords binaryNat (ys,v)).payload.reverse)
    (hacc : d.stacks 36 = [false])
    (hclean : ∀ i : Fin 46, 24 ≤ i.val → i ≠ 24 → i ≠ 35 →
      i ≠ 36 → d.stacks i = [])
    (h7 : d.stacks 7 = []) (h12 : d.stacks 12 = []) :
    ∃ t e, Eval command t d e ∧ t ≤ preparationBudget H W xs ys c v ∧
      e.stacks 7 = (InsertionKeyMachine.keyPayload (List.zipWith (·+·) xs ys)).reverse ∧
      e.stacks 12 = binaryNat (c*v).natAbs ∧ e.regs 24 = decide (c*v < 0) ∧
      e.stacks 36 = [false] ∧
      (∀ i : Fin 46, 24 ≤ i.val → i ≠ 36 → e.stacks i = []) ∧
      (∀ i : Fin 46, i.val < 24 → i ≠ 7 → i ≠ 12 → e.stacks i = d.stacks i) := by
  obtain ⟨t,e,he,ht,he7,he12,hs,he36,hempty,hframe⟩ :=
    command_eval H W xs ys c v hlen hw hx hy d hl hr hacc hclean h7 h12
  have hb := preparationTime_le d.stacks e.stacks t
    (3*(computeBudget H W xs ys c v+routeBudget xs ys c v)+72)
    (by omega) h7 h12 hacc hclean he36 hframe
  rw [hr,hl,List.length_reverse,List.length_reverse] at hb
  refine ⟨t,e,he,?_,he7,he12,hs,he36,hempty,hframe⟩
  unfold preparationBudget
  omega

#print axioms bounded_command_eval

#print axioms volume_le
#print axioms preparationTime_le

#print axioms compute_eval
#print axioms command_eval
end GIR.Complexity.TermProductPreparation
