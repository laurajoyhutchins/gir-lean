import GIR.Complexity.Machine.ProducerTruthLookup

/-! Physical occurrence tally for one side of one advice-key check.
The immutable assignment word is shared with arithmetic. Each selector
record is a unary-delimited variable index; repeats are visited repeatedly.
The selector list is a static projection of block slots and the key,
not a list of precomputed assignment outcomes. -/
namespace GIR.Complexity.ProducerLocalCheckTally
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl (radixWord)

abbrev Data := State 9 7
abbrev Code := Cmd 9 7

def ports : RecordPrograms.Ports 9 7 where
  tag := 4
  present := 5
  found := 6
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def workPorts : ProducerControl.Ports 9 7 := ⟨7,8,0,1,3,4,6⟩

def lookupRegs : Fin 4 → Fin 9 := Fin.castAdd 5
def lookupStacks : Fin 2 → Fin 7 := ![3,4]
theorem lookupRegs_inj : Function.Injective lookupRegs := Fin.castAdd_injective 4 5
theorem lookupStacks_inj : Function.Injective lookupStacks := by decide

def copyAssignment : Code := ProducerControl.copyWord workPorts 2 3 5
def indexForward : Code := .call (StackRoutines.transferProgram 1 4 7 8)
def lookup : Code := liftCommand ProducerTruthLookup.command 0 0 lookupRegs lookupStacks
def clearAssignment : Code := .call (StackRoutines.clearProgram 3 7 8)
def addTruth : Code := .ite 2 (.base (.atom (.push 6 2))) (.base .skip)
def callback : Code := .seq copyAssignment (.seq indexForward (.seq lookup (.seq clearAssignment addTruth)))
def command : Code := RecordPrograms.iterate ports callback

def Invariant (xs : List Bool) (d : Data) : Prop :=
  d.stacks 2 = xs ∧ d.stacks 3 = [] ∧ d.stacks 4 = [] ∧ d.stacks 5 = []

def ValidIndex (xs : List Bool) (bits : List Bool) : Prop :=
  ∃ j < xs.length, bits = radixWord j

def indexOf (bits : List Bool) : Nat := bits.length-1

theorem indexOf_radix (j : Nat) : indexOf (radixWord j) = j := by
  simp [indexOf,radixWord]

def Effect (xs bits : List Bool) (a b : Data) : Prop :=
  b.stacks 6 = if xs[indexOf bits]! then true::a.stacks 6 else a.stacks 6

def callbackCost (xs bits : List Bool) : Nat := 12*xs.length+8*bits.length+30

set_option maxHeartbeats 2000000 in
theorem callback_contract (xs : List Bool) :
    RecordPrograms.CallbackContractWithOn ports callback (fun _ => false)
      (callbackCost xs) (Invariant xs) (Effect xs) (ValidIndex xs) := by
  intro bits tail base valid inv
  obtain ⟨j,hj,rfl⟩ := valid
  let d := RecordPrograms.state ports base false true false tail (radixWord j).reverse
  have df (i : Fin 7) (h0 : i ≠ 0) (h1 : i ≠ 1) : d.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame ports base false true false tail (radixWord j).reverse i h0 h1
  have d0 : d.stacks 0 = tail := RecordPrograms.state_source ports base false true false tail (radixWord j).reverse
  have d1 : d.stacks 1 = (radixWord j).reverse := RecordPrograms.state_payload ports base false true false tail (radixWord j).reverse
  have d2 := (df 2 (by decide) (by decide)).trans inv.1
  have d3 := (df 3 (by decide) (by decide)).trans inv.2.1
  have d4 := (df 4 (by decide) (by decide)).trans inv.2.2.1
  have d5 := (df 5 (by decide) (by decide)).trans inv.2.2.2
  let a := ProducerControl.copyWordResult workPorts 2 3 d
  have ha := ProducerControl.copyWord_eval workPorts 2 3 5
    (by decide) (by decide) (by decide) (by decide) d d5
  have af (i : Fin 7) (hi : i ≠ 3) : a.stacks i = d.stacks i :=
    ProducerControl.copyWord_stack_frame workPorts 2 3 i d hi
  have ar (i : Fin 9) (h7 : i ≠ 7) (h8 : i ≠ 8) : a.regs i = d.regs i :=
    ProducerControl.copyWord_register_frame workPorts 2 3 d i h7 h8
  have a3 : a.stacks 3 = xs := by
    change (ProducerControl.copyWordResult workPorts 2 3 d).stacks 3 = _
    rw [ProducerControl.copyWord_output,d2,d3,List.append_nil]
  let b : Data := ⟨readRegs a.regs 7 8 none,StackRoutines.transferStacks 1 4 a.stacks⟩
  have hb : Eval indexForward (3*(a.stacks 1).length+3) a b :=
    .call _ (ListRegisterProgram.transfer_run 1 4 7 8 (by decide) (by decide) a.regs a.stacks)
  have bf (i : Fin 7) (h1 : i ≠ 1) (h4 : i ≠ 4) : b.stacks i = a.stacks i :=
    StackRoutines.transferStacks_frame 1 4 i a.stacks h1 h4
  have br (i : Fin 9) (h7 : i ≠ 7) (h8 : i ≠ 8) : b.regs i = d.regs i :=
    (StackRoutines.readRegs_frame a.regs 7 8 i none h7 h8).trans (ar i h7 h8)
  have b3 : b.stacks 3 = xs := (bf 3 (by decide) (by decide)).trans a3
  have b4 : b.stacks 4 = radixWord j := by
    change (StackRoutines.transferStacks 1 4 a.stacks) 4 = _
    rw [StackRoutines.transferStacks_dst,af 1 (by decide),d1,af 4 (by decide),d4,
      List.reverse_reverse,List.append_nil]
  have b1 : b.stacks 1 = [] := StackRoutines.transferStacks_src 1 4 a.stacks (by decide)
  let r := b.regs ∘ lookupRegs
  have hp : projectState lookupRegs lookupStacks b = ProducerTruthLookup.state r xs (radixWord j) := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact b3 | exact b4
  obtain ⟨q,hq,hbit⟩ := ProducerTruthLookup.lookup_eval r xs j hj
  rw [← hp] at hq
  let out := ProducerTruthLookup.state q (xs.drop (j+1)) []
  let c := embedState lookupRegs lookupStacks b out
  have hc := eval_liftCommand_from_state ProducerTruthLookup.command 0 0 lookupRegs lookupStacks b
    lookupRegs_inj lookupStacks_inj hq
  have cf (i : Fin 7) (h3 : i ≠ 3) (h4 : i ≠ 4) : c.stacks i = b.stacks i := by
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    fin_cases k
    · exact h3 hk.symm
    · exact h4 hk.symm
  have cr (i : Fin 9) (hi : ∀ k, lookupRegs k ≠ i) : c.regs i = b.regs i := by
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    exact hi k hk
  have c3 : c.stacks 3 = xs.drop (j+1) := embedState_stack lookupRegs lookupStacks b out lookupStacks_inj 0
  have c4 : c.stacks 4 = [] := embedState_stack lookupRegs lookupStacks b out lookupStacks_inj 1
  have cbit : c.regs 2 = xs[j]! :=
    (embedState_register lookupRegs lookupStacks b out lookupRegs_inj 2).trans hbit
  let m : Data := ⟨readRegs c.regs 7 8 none,StackRoutines.clearStacks 3 c.stacks⟩
  have hm : Eval clearAssignment (2*(c.stacks 3).length+3) c m :=
    .call _ (ListRegisterProgram.clear_run 3 7 8 c.regs c.stacks)
  have mf (i : Fin 7) (hi : i ≠ 3) : m.stacks i = c.stacks i :=
    StackRoutines.clearStacks_frame 3 i c.stacks hi
  have mr (i : Fin 9) (h7 : i ≠ 7) (h8 : i ≠ 8) : m.regs i = c.regs i :=
    StackRoutines.readRegs_frame c.regs 7 8 i none h7 h8
  have mbit : m.regs 2 = xs[j]! := (mr 2 (by decide) (by decide)).trans cbit
  have m0 : m.stacks 0 = tail := (mf 0 (by decide)).trans
    ((cf 0 (by decide) (by decide)).trans ((bf 0 (by decide) (by decide)).trans ((af 0 (by decide)).trans d0)))
  have m1 : m.stacks 1 = [] := (mf 1 (by decide)).trans ((cf 1 (by decide) (by decide)).trans b1)
  have m2 : m.stacks 2 = xs := (mf 2 (by decide)).trans
    ((cf 2 (by decide) (by decide)).trans ((bf 2 (by decide) (by decide)).trans ((af 2 (by decide)).trans d2)))
  have m3 : m.stacks 3 = [] := StackRoutines.clearStacks_src 3 c.stacks
  have m4 : m.stacks 4 = [] := (mf 4 (by decide)).trans c4
  have m5 : m.stacks 5 = [] := (mf 5 (by decide)).trans
    ((cf 5 (by decide) (by decide)).trans ((bf 5 (by decide) (by decide)).trans ((af 5 (by decide)).trans d5)))
  have m6 : m.stacks 6 = base.stacks 6 := (mf 6 (by decide)).trans
    ((cf 6 (by decide) (by decide)).trans ((bf 6 (by decide) (by decide)).trans
      ((af 6 (by decide)).trans (df 6 (by decide) (by decide)))))
  have mtag : m.regs 4 = false := (mr 4 (by decide) (by decide)).trans
    ((cr 4 (by decide)).trans ((br 4 (by decide) (by decide)).trans
      (RecordPrograms.state_tag ports base false true false tail (radixWord j).reverse)))
  have mpresent : m.regs 5 = true := (mr 5 (by decide) (by decide)).trans
    ((cr 5 (by decide)).trans ((br 5 (by decide) (by decide)).trans
      (RecordPrograms.state_present ports base false true false tail (radixWord j).reverse)))
  have mfound : m.regs 6 = false := (mr 6 (by decide) (by decide)).trans
    ((cr 6 (by decide)).trans ((br 6 (by decide) (by decide)).trans
      (RecordPrograms.state_found ports base false true false tail (radixWord j).reverse)))
  have hl : (radixWord j).length = j+1 := by simp [radixWord]
  have hdrop : (xs.drop (j+1)).length ≤ xs.length := by simp
  cases hval : xs[j]! with
  | false =>
    have hlast : Eval addTruth 1 m m := .ite_false (mbit.trans hval) (.base (.skip _))
    have hself : RecordPrograms.state ports m false true false tail [] = m :=
      RecordPrograms.state_eq_self ports m false true false tail [] mtag mpresent mfound m0 m1
    refine ⟨(7*(d.stacks 2).length+5)+((3*(a.stacks 1).length+3)+((3*j+3+1)+((2*(c.stacks 3).length+3)+1))),m,?_,⟨m2,m3,m4,m5⟩,?_,?_⟩
    · unfold callbackCost
      simp only [d2,af 1 (by decide),d1,List.length_reverse,c3,hl]
      omega
    · simp [Effect,indexOf_radix,hval,m6]
    · rw [hself]
      exact ha.seq (hb.seq (hc.seq (hm.seq hlast)))
  | true =>
    let next := (StructuredProgram.Atom.push (6 : Fin 7) (2 : Fin 9)).eval m
    have hlast : Eval addTruth 2 m next := .ite_true (mbit.trans hval) (.base (.atom _ _))
    have nf (i : Fin 7) (hi : i ≠ 6) : next.stacks i = m.stacks i := by
      simp [next,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,hi]
    have hself : RecordPrograms.state ports next false true false tail [] = next :=
      RecordPrograms.state_eq_self ports next false true false tail []
        mtag mpresent mfound ((nf 0 (by decide)).trans m0) ((nf 1 (by decide)).trans m1)
    refine ⟨(7*(d.stacks 2).length+5)+((3*(a.stacks 1).length+3)+((3*j+3+1)+((2*(c.stacks 3).length+3)+2))),next,?_,?_,?_,?_⟩
    · unfold callbackCost
      simp only [d2,af 1 (by decide),d1,List.length_reverse,c3,hl]
      omega
    · exact ⟨(nf 2 (by decide)).trans m2,(nf 3 (by decide)).trans m3,
        (nf 4 (by decide)).trans m4,(nf 5 (by decide)).trans m5⟩
    · simp [Effect,indexOf_radix,hval,next,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
        StructuredProgram.State.ofCfg,execInstr,mbit,m6]
    · rw [hself]
      exact ha.seq (hb.seq (hc.seq (hm.seq hlast)))

/-- Each selector contributes one true mark iff the selected variable is
true. The original variable word survives the complete physical scan. -/
theorem tallyFold (xs : List Bool) (ids : List Nat) (acc : List Bool) :
    (ids.map radixWord).foldl (fun a bits => if xs[indexOf bits]! then true::a else a) acc =
      List.replicate (ids.countP fun j => xs[j]!) true ++ acc := by
  induction ids generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.foldl_cons,indexOf_radix,List.countP_cons]
    cases h : xs[j]! with
    | false =>
      simpa only [h, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.zero_add] using ih acc
    | true =>
      simp only [ite_true]
      rw [ih, List.replicate_succ', List.append_assoc]
      rfl

theorem command_eval (xs : List Bool) (ids : List Nat) (suffix : List Bool) (d : Data)
    (valid : ∀ j ∈ ids, j < xs.length)
    (hs : d.stacks 0 = encodeRecords (ids.map radixWord)++suffix)
    (hp : d.stacks 1 = []) (hi : Invariant xs d) :
    ∃ t e, Eval command t d e ∧
      t ≤ 3+RecordPrograms.budget (callbackCost xs) (ids.map radixWord) ∧
      e.stacks 0 = suffix ∧ e.stacks 1 = [] ∧ Invariant xs e ∧
      e.stacks 6 = List.replicate (ids.countP fun j => xs[j]!) true ++ d.stacks 6 := by
  let rs := ids.map radixWord
  have hvalid : ∀ bits ∈ rs, ValidIndex xs bits := by
    intro bits hb
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    exact ⟨j,valid j hj,rfl⟩
  obtain ⟨t,base,ht,hbase,hvis,he⟩ :=
    RecordPrograms.iterate_run_with_on ports callback (fun _ => false) (callbackCost xs)
      (Invariant xs) (Effect xs) (ValidIndex xs) (callback_contract xs) rs suffix d hvalid hi
      (d.regs 4) (d.regs 5) (d.regs 6)
  have hself := RecordPrograms.state_eq_self ports d (d.regs 4) (d.regs 5) (d.regs 6)
    (encodeRecords rs++suffix) [] rfl rfl rfl hs hp
  rw [hself] at he
  have hunread (ys : List (List Bool)) : RecordPrograms.unread (fun _ => false) ys suffix = suffix := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [RecordPrograms.unread] using ih
  let e := RecordPrograms.state ports base false true (rs.any fun _ => false)
    (RecordPrograms.unread (fun _ => false) rs suffix) []
  have hfold := hvis.fold_of_false (fun _ _ => rfl) (fun a => a.stacks 6)
    (fun a bits => if xs[indexOf bits]! then true::a else a) (fun _ _ _ h => h)
  rw [show rs = ids.map radixWord from rfl,tallyFold] at hfold
  have hf (i : Fin 7) (h0 : i ≠ 0) (h1 : i ≠ 1) : e.stacks i = base.stacks i :=
    RecordPrograms.state_stack_frame ports base false true (rs.any fun _ => false)
      (RecordPrograms.unread (fun _ => false) rs suffix) [] i h0 h1
  refine ⟨t,e,he,ht,?_,RecordPrograms.state_payload ports base _ _ _ _ _,?_,?_⟩
  · change (RecordPrograms.state ports base false true _ _ []).stacks ports.source = _
    rw [RecordPrograms.state_source,hunread]
  · exact ⟨(hf 2 (by decide) (by decide)).trans hbase.1,
      (hf 3 (by decide) (by decide)).trans hbase.2.1,
      (hf 4 (by decide) (by decide)).trans hbase.2.2.1,
      (hf 5 (by decide) (by decide)).trans hbase.2.2.2⟩
  · exact (hf 6 (by decide) (by decide)).trans hfold

#print axioms callback_contract
#print axioms command_eval
end GIR.Complexity.ProducerLocalCheckTally
