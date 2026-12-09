import GIR.Complexity.Machine.InsertionRecordDispatch

/-! Actual stop-at-first-match iteration over the serialized polynomial.
The callback is fixed: clear an old magnitude, inspect the current term,
dispatch on the comparison flag, restore iterator controls. The bound on
the retained magnitude is part of the invariant, not an uncharged reset. -/
namespace GIR.Complexity.InsertionRecordIterator
open GIR.Counting GIR.Algebra GIR.Scheme
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding BinaryArithmetic
open TermHeaderMachine (Data Code)
open InsertionKeyMachine (keyPayload)

def ports : RecordPrograms.Ports 16 12 where
  tag := 0
  present := 1
  found := 4
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def test (e : Exponent) (bits : List Bool) : Bool :=
  match readTermWords bits with
  | none => false
  | some w => decide (e = w.coordinates.map BinaryArithmetic.toNat)

theorem test_payload (e f : Exponent) (v : Int) :
    test e (termWords binaryNat (f,v)).payload = decide (e = f) := by
  have h := congrArg Prod.fst (termWords_term binaryNat BatchRecordModel.binaryNat_toNat (f,v))
  change ((termWords binaryNat (f,v)).coordinates.map BinaryArithmetic.toNat) = f at h
  simp [test,h]

def admissible (H : Nat) (bits : List Bool) : Prop :=
  ∃ (f : Exponent) (v : Int), bits = (termWords binaryNat (f,v)).payload ∧
    (termWords binaryNat (f,v)).magnitude.length ≤ H

def invariant (e : Exponent) (H : Nat) (d : Data) : Prop :=
  d.stacks 2 = [] ∧ d.stacks 3 = [] ∧ (d.stacks 4).length ≤ H ∧
  d.stacks 5 = [] ∧ d.stacks 6 = [] ∧ d.stacks 7 = (keyPayload e).reverse ∧
  d.stacks 8 = [] ∧ d.stacks 9 = []

def effect (e : Exponent) (bits : List Bool) (a b : Data) : Prop :=
  b.stacks 10 = (if test e bits then a.stacks 10 else true :: (Encoding.frame bits ++ a.stacks 10)) ∧
  (if test e bits then ∃ w : TermWords, readTermWords bits = some w ∧
      b.stacks 4 = w.magnitude ∧ b.regs 12 = w.negative
    else b.stacks 4 = [])

def cost (e : Exponent) (H : Nat) (bits : List Bool) : Nat :=
  60*(bits.length+(keyPayload e).length+H+1)+20

def reset : Code := .seq (RecordPrograms.atom (.set 0 false))
  (RecordPrograms.atom (.set 1 true))
def resetState (d : Data) : Data :=
  ⟨Function.update (Function.update d.regs 0 false) 1 true,d.stacks⟩

theorem reset_eval (d : Data) : Eval reset 2 d (resetState d) := by
  exact (Eval.base (StructuredProgram.Eval.atom (.set 0 false) d)).seq
    (Eval.base (StructuredProgram.Eval.atom (.set 1 true) _))

def callback : Code := .seq InsertionRecordDispatch.clearMagnitude
  (.seq InsertionRecordInspection.command (.seq InsertionRecordDispatch.command reset))

theorem callback_contract (e : Exponent) (H : Nat) :
    RecordPrograms.CallbackContractWithOn ports callback (test e) (cost e H)
      (invariant e H) (effect e) (admissible H) := by
  intro bits tail base hv hi
  obtain ⟨f,v,rfl,hmag⟩ := hv
  let w := termWords binaryNat (f,v)
  let d := RecordPrograms.state ports base false true false tail w.payload.reverse
  rcases hi with ⟨h2,h3,h4,h5,h6,h7,h8,h9⟩
  let a := InsertionRecordDispatch.cleared 4 d
  have ha : Eval InsertionRecordDispatch.clearMagnitude (2*(d.stacks 4).length+3) d a :=
    InsertionRecordDispatch.clear_eval 4 d
  have ha1 : a.stacks 1 = w.payload.reverse := by
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports]
  have hac : ∀ i : Fin 12, 2 ≤ i.val → i.val ≤ 6 → a.stacks i = [] := by
    intro i hl hu
    fin_cases i <;> simp_all [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports]
  have ha7 : a.stacks 7 = (keyPayload e).reverse := by
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports,h7]
  have ha8 : a.stacks 8 = [] := by
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports,h8]
  have ha9 : a.stacks 9 = [] := by
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports,h9]
  obtain ⟨t,b,hb,ht,heq,hsign,hb0,hb4,hb5,hb7,hb6,hb8,hb9,hb1,hb2,hb3,hb10,_⟩ :=
    InsertionRecordInspection.command_eval e f v a ha1 hac ha7 ha8 ha9
  obtain ⟨u,c,hc,hu,hc5,hc4,hc10,hcs,hcr⟩ :=
    InsertionRecordDispatch.dispatch_eval b w.payload hb5
  let out := resetState c
  have hflag : out.regs 4 = test e w.payload := by
    simp [out,resetState,hcr 4 (by decide),heq,w,test_payload]
  have hout0 : out.stacks 0 = tail := by
    change c.stacks 0 = tail
    rw [hcs 0 (by decide) (by decide) (by decide),hb0]
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports]
  have hout1 : out.stacks 1 = [] := hcs 1 (by decide) (by decide) (by decide) |>.trans hb1
  have hstate : RecordPrograms.state ports out false true (test e w.payload) tail [] = out := by
    apply RecordPrograms.state_eq_self
    · simp [out,resetState,ports]
    · simp [out,resetState,ports]
    · exact hflag
    · exact hout0
    · exact hout1
  have hbase10 : a.stacks 10 = base.stacks 10 := by
    simp [a,d,InsertionRecordDispatch.cleared,StackRoutines.clearStacks,RecordPrograms.state,ports]
  have hd4 : d.stacks 4 = base.stacks 4 := by simp [d,RecordPrograms.state,ports]
  have hkeylen : (keyPayload f).length ≤ w.payload.length := by
    change (encodeRecords w.coordinates).length ≤ w.payload.length
    simp [TermWords.payload]
    omega
  have hmlen : w.magnitude.length ≤ w.payload.length := by
    have hl := TermWords.payload_length w
    omega
  refine ⟨(2*(d.stacks 4).length+3)+(t+(u+2)),out,?_,?_,?_,?_⟩
  · change t ≤ 10*w.payload.length+9*w.magnitude.length+23*(keyPayload f).length+
      20*(keyPayload e).length+40 at ht
    rw [hb4] at hu
    change u ≤ 5*w.payload.length+2*w.magnitude.length+11 at hu
    rw [hd4]
    unfold cost
    change _ ≤ 60*(w.payload.length+(keyPayload e).length+H+1)+20
    omega
  · refine ⟨?_,?_,?_,hc5,?_,?_,?_,?_⟩
    · exact (hcs 2 (by decide) (by decide) (by decide)).trans hb2
    · exact (hcs 3 (by decide) (by decide) (by decide)).trans hb3
    · change (c.stacks 4).length ≤ H
      rw [hc4,hb4,heq]
      by_cases hf : e = f <;> simp [hf,w,hmag]
    · exact (hcs 6 (by decide) (by decide) (by decide)).trans hb6
    · exact (hcs 7 (by decide) (by decide) (by decide)).trans (hb7.trans ha7)
    · exact (hcs 8 (by decide) (by decide) (by decide)).trans hb8
    · exact (hcs 9 (by decide) (by decide) (by decide)).trans hb9
  · unfold effect
    change c.stacks 10 = _ ∧ _
    rw [hc10,hb10,hbase10,heq]
    have ht' : test e w.payload = decide (e = f) := test_payload e f v
    change _ ∧ (if test e w.payload then _ else _)
    rw [ht']
    refine ⟨rfl,?_⟩
    by_cases hf : e = f
    · simp only [hf,decide_true,ite_true]
      exact ⟨w,readTermWords_payload w,by simpa [heq,hf,hb4,out,resetState] using hc4,
        by simpa [out,resetState,hcr 12 (by decide)] using hsign⟩
    · simp [hf,hc4,heq,out,resetState]
  · rw [hstate]
    exact ha.seq (hb.seq (hc.seq (reset_eval c)))

def command : Code := RecordPrograms.iterate ports callback

def records (p : Poly) : List (List Bool) :=
  (p.map (termWords binaryNat)).map TermWords.payload

/-- The iterator stops at the first matching key; its exact residual
source and ordered physical effects are exposed to the terminal splice.
The same fixed command works for every polynomial and query. -/
theorem command_eval (e : Exponent) (H : Nat) (p : Poly) (base : Data)
    (hi : invariant e H base)
    (hp : ∀ term ∈ p, (termWords binaryNat term).magnitude.length ≤ H)
    (trailer : List Bool) (v pr flag : Bool) :
    ∃ (t : Nat) (next : Data),
      t ≤ 3+RecordPrograms.budget (cost e H) (records p) ∧ invariant e H next ∧
      RecordPrograms.Visits (test e) (effect e) (records p) base next ∧
      Eval command t (RecordPrograms.state ports base v pr flag (encodeRecords (records p)++trailer) [])
        (RecordPrograms.state ports next false true ((records p).any (test e))
          (RecordPrograms.unread (test e) (records p) trailer) []) := by
  have hv : ∀ bits ∈ records p, admissible H bits := by
    intro bits hb
    obtain ⟨w,hw,hb⟩ := List.mem_map.mp hb
    obtain ⟨term,ht,rfl⟩ := List.mem_map.mp hw
    rcases term with ⟨f,c⟩
    exact ⟨f,c,hb.symm,hp _ ht⟩
  exact RecordPrograms.iterate_run_with_on ports callback (test e) (cost e H)
    (invariant e H) (effect e) (admissible H) (callback_contract e H)
    (records p) trailer base hv hi v pr flag

/-! Identify the ordered iterator history with the actual first-match
cursor, without recomputing the search inside the command. The inspected
list is stored in reverse order. In the exhausted case the iterator has
consumed the terminating false tag, unlike the hit case. -/

/-- The semantic search result used only to state the port postcondition. -/
def search (e : Exponent) (rev : Poly) : Poly → Poly × Option (Int × Poly)
  | [] => (rev,none)
  | (f,v)::rest =>
    if e = f then (rev,some (v,rest))
    else search e ((f,v)::rev) rest

def residual (hit : Option (Int × Poly)) (trailer : List Bool) : List Bool :=
  match hit with
  | none => trailer
  | some (_,rest) => encodeRecords (records rest) ++ trailer

theorem search_control (e : Exponent) (rev p : Poly) (trailer : List Bool) :
    (records p).any (test e) = (search e rev p).2.isSome ∧
    RecordPrograms.unread (test e) (records p) trailer =
      residual (search e rev p).2 trailer := by
  induction p generalizing rev with
  | nil => exact ⟨rfl,rfl⟩
  | cons t rest ih =>
    rcases t with ⟨f,v⟩
    by_cases he : e = f
    · simp [records,search,RecordPrograms.unread,test_payload,he,residual]
    · simpa only [records,List.map_cons,List.any_cons,test_payload,he,decide_false,
        Bool.false_or,search,if_false,RecordPrograms.unread,Bool.false_eq_true] using
        ih ((f,v)::rev)

def retained (e : Exponent) (hit : Option (Int × Poly)) (d : Data) : Prop :=
  match hit with
  | none => d.stacks 4 = []
  | some (v,_) => d.stacks 4 = (termWords binaryNat (e,v)).magnitude ∧
      d.regs 12 = (termWords binaryNat (e,v)).negative

theorem visits_exact (e : Exponent) (rev p : Poly) (base next : Data)
    (hrev : base.stacks 10 = encodeRecords (records rev))
    (hempty : base.stacks 4 = [])
    (hv : RecordPrograms.Visits (test e) (effect e) (records p) base next) :
    next.stacks 10 = encodeRecords (records (search e rev p).1) ∧
      retained e (search e rev p).2 next := by
  induction p generalizing rev base next with
  | nil =>
    change RecordPrograms.Visits (test e) (effect e) [] base next at hv
    cases hv
    exact ⟨hrev,hempty⟩
  | cons t rest ih =>
    rcases t with ⟨f,v⟩
    let w := termWords binaryNat (f,v)
    change RecordPrograms.Visits (test e) (effect e) (w.payload::records rest) base next at hv
    have htest : test e w.payload = decide (e = f) := test_payload e f v
    cases hv with
    | hit ht hstep =>
      have he : e = f := of_decide_eq_true (htest.symm.trans ht)
      have hs := hstep.1
      have hc := hstep.2
      change next.stacks 10 = (if test e w.payload then base.stacks 10 else _) at hs
      change (if test e w.payload then _ else _) at hc
      rw [ht] at hs hc
      simp only [ite_true] at hs hc
      obtain ⟨z,hz,hm,hsg⟩ := hc
      change readTermWords w.payload = some z at hz
      rw [readTermWords_payload] at hz
      have hz' : w = z := Option.some.inj hz
      subst z
      subst f
      exact ⟨by simpa [search] using hs.trans hrev,
        by simpa [search,retained,w] using And.intro hm hsg⟩
    | miss ht hstep htail =>
      have he : e ≠ f := by
        intro h
        have hh : test e w.payload = true := htest.trans (by simp [h])
        rw [ht] at hh
        cases hh
      have hs := hstep.1
      have hc := hstep.2
      change _ = (if test e w.payload then base.stacks 10 else _) at hs
      change (if test e w.payload then _ else _) at hc
      rw [ht] at hs hc
      simp only [Bool.false_eq_true,if_false] at hs hc
      have hrev' : _ = encodeRecords (records ((f,v)::rev)) :=
        hs.trans (by rw [hrev]; rfl)
      simpa only [search,he,if_false] using
        ih ((f,v)::rev) _ next hrev' hc htail

/-- Both terminal shapes, including the consumed list terminator in the
exhausted case, are explicit in the actual finite trace postcondition. -/
theorem exact_execution (e : Exponent) (H : Nat) (p : Poly) (base : Data)
    (hi : invariant e H base)
    (hp : ∀ term ∈ p, (termWords binaryNat term).magnitude.length ≤ H)
    (hrev : base.stacks 10 = encodeRecords [])
    (hempty : base.stacks 4 = []) (trailer : List Bool) (v pr flag : Bool) :
    let result := search e [] p
    ∃ (t : Nat) (out : Data),
      Eval command t
        (RecordPrograms.state ports base v pr flag (encodeRecords (records p)++trailer) []) out ∧
      t ≤ 3+RecordPrograms.budget (cost e H) (records p) ∧ invariant e H out ∧
      out.regs 4 = result.2.isSome ∧ out.stacks 0 = residual result.2 trailer ∧
      out.stacks 10 = encodeRecords (records result.1) ∧ retained e result.2 out := by
  dsimp only
  obtain ⟨t,next,ht,hn,hvis,he⟩ := command_eval e H p base hi hp trailer v pr flag
  obtain ⟨hfound,hunread⟩ := search_control e [] p trailer
  obtain ⟨hprefix,hmag⟩ := visits_exact e [] p base next hrev hempty hvis
  rw [hfound,hunread] at he
  let out := RecordPrograms.state ports next false true (search e [] p).2.isSome
    (residual (search e [] p).2 trailer) []
  refine ⟨t,out,he,ht,?_,?_,?_,?_,?_⟩
  · simpa [out,invariant,RecordPrograms.state,ports] using hn
  · simp [out,RecordPrograms.state,ports]
  · simp [out,RecordPrograms.state,ports]
  · simpa [out,RecordPrograms.state,ports] using hprefix
  · cases hh : (search e [] p).2 with
    | none => simpa [out,retained,hh,RecordPrograms.state,ports] using hmag
    | some pair =>
      rcases pair with ⟨v,rest⟩
      simpa [out,retained,hh,RecordPrograms.state,ports] using hmag

#print axioms search_control
#print axioms visits_exact
#print axioms exact_execution

#print axioms test_payload
#print axioms reset_eval
#print axioms callback_contract
#print axioms command_eval
end GIR.Complexity.InsertionRecordIterator
