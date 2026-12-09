import GIR.Complexity.Machine.InsertionScan

/-! Composition of actual post-search insertion operations. The
matching magnitude/sign or the exhausted cursor determines the sum;
the replacement and splice operate on the resulting physical ports. -/
namespace GIR.Complexity.InsertionFinish
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open InsertionCoefficientRouting (Data Code)
open InsertionRecordIterator (records retained search)

def oldValue (hit : Option (Int × Poly)) : Int :=
  match hit with
  | none => 0
  | some (v,_) => v

def addBudget (c v : Int) : Nat :=
  let w := (binaryNat c.natAbs).length + (binaryNat v.natAbs).length + 1
  100*w^2+134*w+63

theorem add_eval (k : Exponent) (c : Int) (hit : Option (Int × Poly)) (d : Data)
    (hr : InsertionCoefficientRouting.ready d)
    (hc : d.stacks 12 = binaryNat c.natAbs)
    (hs : d.regs 24 = decide (c < 0))
    (hf : d.regs 4 = hit.isSome)
    (hv : retained k hit (InsertionScan.view d)) :
    ∃ t a, Eval InsertionCoefficientRouting.command t d a ∧
      t ≤ addBudget c (oldValue hit) ∧
      a.stacks 13 = binaryNat (c+oldValue hit).natAbs ∧
      a.regs 25 = decide (c+oldValue hit < 0) ∧
      (∀ i : Fin 24, i ≠ 4 → i ≠ 13 → a.stacks i = d.stacks i) := by
  cases hit with
  | none =>
    have h4 : d.stacks 4 = [] := hv
    obtain ⟨t,a,ha,ht,hm,hsg,hframe⟩ :=
      InsertionCoefficientRouting.exhausted_eval d hr c hc hs hf h4
    refine ⟨t,a,ha,?_,?_,?_,hframe⟩
    · simpa [addBudget,oldValue,hc,binaryNat_zero] using ht
    · simpa [oldValue] using hm
    · simpa [oldValue] using hsg
  | some pair =>
    rcases pair with ⟨v,rest⟩
    have h4 : d.stacks 4 = binaryNat v.natAbs := hv.1
    have h12 : d.regs 12 = decide (v < 0) := hv.2
    obtain ⟨t,a,ha,ht,hm,hsg,_,_,_⟩ :=
      InsertionCoefficientRouting.add_eval d hr c v hc h4 hs h12
    refine ⟨t+1,a,Eval.ite_true hf ha,?_,?_,?_,?_⟩
    · rw [hc,h4] at ht
      change t+1 ≤ 100*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length+1)^2+
        134*((binaryNat c.natAbs).length+(binaryNat v.natAbs).length+1)+63
      omega
    · simp [hm,oldValue]
    · change a.regs 25 = decide (c+v < 0)
      exact hsg
    · intro i _ hi
      simp [hm,hi]

def command : Code := .seq InsertionCoefficientRouting.command
  (.seq InsertionReplacement.command InsertionTerminal.command)

def replacementBudget (k : Exponent) (z : Int) : Nat :=
  10*(InsertionKeyMachine.keyPayload k).length+
  15*(binaryNat z.natAbs).length+
  3*(termWords binaryNat (k,z)).payload.length+29

def finishBudget (k : Exponent) (c : Int) (rev : Poly) (hit : Option (Int × Poly)) : Nat :=
  addBudget c (oldValue hit)+replacementBudget k (c+oldValue hit)+
  10*(encodeRecords (records rev)).length+
  5*(termWords binaryNat (k,c+oldValue hit)).payload.length+17

theorem command_eval (k : Exponent) (c : Int) (rev : Poly) (hit : Option (Int × Poly))
    (d : Data)
    (hr : InsertionCoefficientRouting.ready d)
    (hc : d.stacks 12 = binaryNat c.natAbs)
    (hs : d.regs 24 = decide (c < 0))
    (hf : d.regs 4 = hit.isSome)
    (hv : retained k hit (InsertionScan.view d))
    (hq : d.stacks 7 = (InsertionKeyMachine.keyPayload k).reverse)
    (h10 : d.stacks 10 = encodeRecords (records rev))
    (h0 : d.stacks 0 = encodeRecords (records (InsertionScan.suffix hit)))
    (hclean : ∀ i : Fin 24, 19 ≤ i.val → d.stacks i = []) :
    ∃ t out, Eval command t d out ∧ t ≤ finishBudget k c rev hit ∧
      out.stacks 0 = encodeRecords (InsertionRecordSplice.splice
        (c+oldValue hit).natAbs (records rev)
        (termWords binaryNat (k,c+oldValue hit)).payload
        (records (InsertionScan.suffix hit))) ∧
      out.stacks 10 = [] ∧ out.stacks 22 = [] := by
  let z := c+oldValue hit
  obtain ⟨n,a,ha,hn,ham,has,haf⟩ := add_eval k c hit d hr hc hs hf hv
  have haq : a.stacks 7 = (InsertionKeyMachine.keyPayload k).reverse :=
    (haf 7 (by decide) (by decide)).trans hq
  have hac : ∀ i : Fin 24, 19 ≤ i.val → a.stacks i = [] := by
    intro i hi
    have h4 : i ≠ 4 := by intro h; rw [h] at hi; omega
    have h13 : i ≠ 13 := by intro h; rw [h] at hi; omega
    exact (haf i h4 h13).trans (hclean i hi)
  obtain ⟨m,b,hb,hm,hbs,_,_⟩ :=
    InsertionReplacement.command_eval k z a haq ham has hac
  have hb10 : b.stacks 10 = encodeRecords (records rev) := by
    rw [hbs,Function.update_of_ne (by decide : (10 : Fin 24) ≠ 22)]
    exact (haf 10 (by decide) (by decide)).trans h10
  have hb0 : b.stacks 0 = encodeRecords (records (InsertionScan.suffix hit)) := by
    rw [hbs,Function.update_of_ne (by decide : (0 : Fin 24) ≠ 22)]
    exact (haf 0 (by decide) (by decide)).trans h0
  have hb13 : b.stacks 13 = binaryNat z.natAbs := by
    rw [hbs,Function.update_of_ne (by decide : (13 : Fin 24) ≠ 22)]
    exact ham
  have hb22 : b.stacks 22 = (termWords binaryNat (k,z)).payload.reverse := by
    rw [hbs,Function.update_self]
  obtain ⟨l,out,he,hl,ho,h10',h22',_,_⟩ :=
    InsertionTerminal.command_eval z.natAbs (records rev)
      (records (InsertionScan.suffix hit)) (termWords binaryNat (k,z)).payload
      b hb10 hb13 hb0 hb22
  refine ⟨n+(m+l),out,ha.seq (hb.seq he),?_,ho,h10',h22'⟩
  unfold finishBudget replacementBudget
  change _ ≤ _ at hm
  dsimp [z] at hm hl
  omega

/-- The pure post-search record splice agrees with the original
first-match insertion semantics, even for duplicate keys. -/
theorem splice_search (k : Exponent) (c : Int) (rev p : Poly) :
    let result := search k rev p
    InsertionRecordSplice.splice (c+oldValue result.2).natAbs
      (records result.1) (termWords binaryNat (k,c+oldValue result.2)).payload
      (records (InsertionScan.suffix result.2)) =
      records (InsertionCursor.scan k c rev p) := by
  induction p generalizing rev with
  | nil =>
    simp [search,oldValue,InsertionScan.suffix,InsertionRecordSplice.splice,
      InsertionCursor.scan,records]
    by_cases h : c = 0 <;> simp [h]
  | cons t rest ih =>
    rcases t with ⟨f,v⟩
    by_cases h : k = f
    · subst f
      simp [search,oldValue,InsertionScan.suffix,InsertionRecordSplice.splice,
        InsertionCursor.scan,records]
      by_cases hz : c+v = 0 <;> simp [hz]
    · simpa only [search,h,if_false,InsertionCursor.scan,beq_iff_eq] using ih ((f,v)::rev)

#print axioms add_eval
#print axioms command_eval
#print axioms splice_search
end GIR.Complexity.InsertionFinish
