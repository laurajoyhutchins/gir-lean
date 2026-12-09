import GIR.Complexity.Machine.ProducerAssignmentGuard

/-! Actual guard execution from the five retained source words.
The dense truth word is shared by both local checks and arithmetic.
All previous workspace contents, source copies, and linked commands
are charged. No guard-result assumption remains at this layer. -/
namespace GIR.Complexity.ProducerAssignmentGuard
open OAI.Algorithms.SubexponentialSAT StructuredCalls BitProgram ProgramEncoding
open ProducerControl ProducerLocalCheckSpec

theorem clearWords_eval (ps : List (Fin 20)) (d : Data) :
    ∃ t e, Eval (clearWords ps) t d e ∧
      t ≤ (ps.map (fun i => 2*(d.stacks i).length+3)).sum ∧
      ∀ i, e.stacks i = if i ∈ ps then [] else d.stacks i := by
  induction ps generalizing d with
  | nil => exact ⟨0,d,.base (.skip _),by simp,by intro i; simp⟩
  | cons i ps ih =>
    let a : Data := ⟨readRegs d.regs 13 14 none,StackRoutines.clearStacks i d.stacks⟩
    have ha : Eval (.call (StackRoutines.clearProgram i 13 14))
        (2*(d.stacks i).length+3) d a :=
      .call _ (ListRegisterProgram.clear_run i 13 14 d.regs d.stacks)
    obtain ⟨t,e,he,ht,hout⟩ := ih a
    have hlen (j : Fin 20) : (a.stacks j).length ≤ (d.stacks j).length := by
      by_cases hj : j = i <;> simp [a,StackRoutines.clearStacks,hj]
    have sum_le (ys : List (Fin 20)) :
        (ys.map (fun j => 2*(a.stacks j).length+3)).sum ≤
          (ys.map (fun j => 2*(d.stacks j).length+3)).sum := by
      induction ys with
      | nil => simp
      | cons j js hjs =>
        simp only [List.map_cons,List.sum_cons]
        have h := hlen j
        omega
    refine ⟨_,e,ha.seq he,?_,?_⟩
    · have h := sum_le ps
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro j
      rw [hout]
      by_cases hj : j ∈ ps
      · simp [hj]
      · by_cases hji : j = i <;> simp [hj,hji,a,StackRoutines.clearStacks]

def copyCost (d : Data) : Nat :=
  (7*(d.stacks 15).length+5)+(7*(d.stacks 16).length+5)+
  (7*(d.stacks 17).length+5)+(7*(d.stacks 18).length+5)+(7*(d.stacks 19).length+5)

def copied (d : Data) : Fin 20 → List Bool := fun i =>
  if i = 0 then d.stacks 15 else if i = 1 then d.stacks 16
  else if i = 11 then d.stacks 17 else if i = 13 then d.stacks 18
  else if i = 14 then d.stacks 19 else d.stacks i

/-- Five independent measured copies, all from retained input words.
The destination stacks are empty after clearWork. -/
theorem copyInputs_eval (d : Data) (h : ∀ i ∈ workPorts, d.stacks i = []) :
    ∃ e, Eval copyInputs (copyCost d) d e ∧ e.stacks = copied d := by
  let a := copyWordResult ports 15 0 d
  let b := copyWordResult ports 16 1 a
  let c := copyWordResult ports 17 11 b
  let m := copyWordResult ports 18 13 c
  let e := copyWordResult ports 19 14 m
  have af (i : Fin 20) (hi : i ≠ 0) : a.stacks i = d.stacks i :=
    copyWord_stack_frame ports 15 0 i d hi
  have bf (i : Fin 20) (hi : i ≠ 1) : b.stacks i = a.stacks i :=
    copyWord_stack_frame ports 16 1 i a hi
  have cf (i : Fin 20) (hi : i ≠ 11) : c.stacks i = b.stacks i :=
    copyWord_stack_frame ports 17 11 i b hi
  have mf (i : Fin 20) (hi : i ≠ 13) : m.stacks i = c.stacks i :=
    copyWord_stack_frame ports 18 13 i c hi
  have ef (i : Fin 20) (hi : i ≠ 14) : e.stacks i = m.stacks i :=
    copyWord_stack_frame ports 19 14 i m hi
  have a12 := (af 12 (by decide)).trans (h 12 (by decide))
  have b12 := (bf 12 (by decide)).trans a12
  have c12 := (cf 12 (by decide)).trans b12
  have m12 := (mf 12 (by decide)).trans c12
  have ha := copyWord_eval ports 15 0 12 (by decide) (by decide) (by decide) (by decide) d (h 12 (by decide))
  have hb := copyWord_eval ports 16 1 12 (by decide) (by decide) (by decide) (by decide) a a12
  have hc := copyWord_eval ports 17 11 12 (by decide) (by decide) (by decide) (by decide) b b12
  have hm := copyWord_eval ports 18 13 12 (by decide) (by decide) (by decide) (by decide) c c12
  have he := copyWord_eval ports 19 14 12 (by decide) (by decide) (by decide) (by decide) m m12
  have htrace := ha.seq (hb.seq (hc.seq (hm.seq (he.seq (.base (.skip _))))))
  have hcost : (7*(d.stacks 15).length+5)+
      ((7*(a.stacks 16).length+5)+((7*(b.stacks 17).length+5)+
        ((7*(c.stacks 18).length+5)+((7*(m.stacks 19).length+5)+0)))) = copyCost d := by
    rw [af 16 (by decide),bf 17 (by decide),af 17 (by decide),
      cf 18 (by decide),bf 18 (by decide),af 18 (by decide),
      mf 19 (by decide),cf 19 (by decide),bf 19 (by decide),af 19 (by decide)]
    unfold copyCost
    omega
  rw [hcost] at htrace
  refine ⟨e,htrace,?_⟩
  funext i
  fin_cases i <;> simp [e,m,c,b,a,copied,copyWordResult,StackRoutines.copyStacks,
    Function.update_same,Function.update_noteq,h 0 (by decide),h 1 (by decide),h 11 (by decide),h 13 (by decide),h 14 (by decide)]

structure Input (members bits : List Bool) (rows : List CheckRow) (eta gamma : List Nat)
    (d : Data) : Prop where
  membership : d.stacks 15 = members.reverse
  assignment : d.stacks 16 = bits.reverse
  selectors : d.stacks 17 = ProducerLocalCheckLoop.archive rows
  etaPath : d.stacks 18 = radixWords eta
  gammaPath : d.stacks 19 = radixWords gamma

def allowance (members : List Bool) (truth : List Bool) (rows : List CheckRow)
    (eta gamma : List Nat) (d : Data) : Nat :=
  (workPorts.map (fun i => 2*(d.stacks i).length+3)).sum+copyCost d+
    5*members.length+3+
    rows.length*(ProducerLocalCheckLoop.finiteRowBudget truth rows eta gamma+1)+5

set_option maxHeartbeats 4000000 in
theorem command_eval (members bits : List Bool) (rows : List CheckRow)
    (eta gamma : List Nat) (d : Data)
    (hlen : bits.length = members.countP id)
    (he : eta.length = rows.length) (hg : gamma.length = rows.length)
    (valid : ∀ r ∈ rows, (∀ j ∈ r.leftIds, j < members.length) ∧
      (∀ j ∈ r.rightIds, j < members.length))
    (h : Input members bits rows eta gamma d) :
    let truth := ProducerAssignmentWord.dense members bits
    ∃ t e, t ≤ allowance members truth rows eta gamma d ∧ Eval command t d e ∧
      e.regs 11 = ProducerLocalCheckLoop.allPass truth rows eta gamma ∧
      e.stacks 3 = truth ∧ (∀ i : Fin 20, 15 ≤ i.val → e.stacks i = d.stacks i) := by
  dsimp only
  let truth := ProducerAssignmentWord.dense members bits
  obtain ⟨u,a,ha,hu,af⟩ := clearWords_eval workPorts d
  have az (i : Fin 20) (hi : i ∈ workPorts) : a.stacks i = [] := by rw [af,if_pos hi]
  have ar (i : Fin 20) (hi : i ∉ workPorts) : a.stacks i = d.stacks i := by rw [af,if_neg hi]
  obtain ⟨b,hb,bf⟩ := copyInputs_eval a az
  have b0 : b.stacks 0 = members.reverse := by rw [bf]; exact (ar 15 (by decide)).trans h.membership
  have b1 : b.stacks 1 = bits.reverse := by rw [bf]; exact (ar 16 (by decide)).trans h.assignment
  have b3 : b.stacks 3 = [] := by rw [bf]; exact az 3 (by decide)
  have b11 : b.stacks 11 = ProducerLocalCheckLoop.archive rows := by rw [bf]; exact (ar 17 (by decide)).trans h.selectors
  have b13 : b.stacks 13 = radixWords eta := by rw [bf]; exact (ar 18 (by decide)).trans h.etaPath
  have b14 : b.stacks 14 = radixWords gamma := by rw [bf]; exact (ar 19 (by decide)).trans h.gammaPath
  have bframe (i : Fin 20) (hi : 15 ≤ i.val) : b.stacks i = d.stacks i := by
    rw [bf]
    fin_cases i <;> simp_all [copied,workPorts] <;> exact ar _ (by decide)
  have bz (i : Fin 20) (hi : i.val < 15) (h0 : i ≠ 0) (h1 : i ≠ 1)
      (h11 : i ≠ 11) (h13 : i ≠ 13) (h14 : i ≠ 14) : b.stacks i = [] := by
    rw [bf]
    simp only [copied,h0,h1,h11,h13,h14,if_false]
    apply az
    fin_cases i <;> simp_all [workPorts]
  let r := b.regs ∘ expandRegs
  have hp : projectState expandRegs expandStacks b =
      ProducerAssignmentWord.state r members.reverse bits.reverse [] := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact b0 | exact b1 | exact b3
  obtain ⟨q,hq⟩ := ProducerAssignmentWord.reversed_command_eval r members bits hlen
  rw [← hp] at hq
  let out := ProducerAssignmentWord.ready q [] [] truth
  let c := embedState expandRegs expandStacks b out
  have hc := eval_liftCommand_from_state ProducerAssignmentWord.command 0 2 expandRegs expandStacks b
    expandRegs_inj expandStacks_inj hq
  have cf (i : Fin 20) (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3) : c.stacks i = b.stacks i := by
    apply embedState_stack_frame
    rintro ⟨j,hj⟩
    fin_cases j
    · exact h0 hj.symm
    · exact h1 hj.symm
    · exact h3 hj.symm
  have c0 : c.stacks 0 = [] := embedState_stack expandRegs expandStacks b out expandStacks_inj 0
  have c1 : c.stacks 1 = [] := embedState_stack expandRegs expandStacks b out expandStacks_inj 1
  have c3 : c.stacks 3 = truth := embedState_stack expandRegs expandStacks b out expandStacks_inj 2
  have ci : ProducerLocalCheckLoop.InputReady truth rows eta gamma
      (projectState checkRegs checkStacks c) := by
    constructor
    · exact (cf 11 (by decide) (by decide) (by decide)).trans b11
    · exact (cf 13 (by decide) (by decide) (by decide)).trans b13
    · exact (cf 14 (by decide) (by decide) (by decide)).trans b14
    · exact c3
    · exact (cf 12 (by decide) (by decide) (by decide)).trans (bz 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · intro i hi h3
      fin_cases i <;> first | exact c0 | exact c1 | contradiction | omega |
        exact (cf _ (by decide) (by decide) (by decide)).trans
          (bz _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hv : ∀ r ∈ rows, (∀ j ∈ r.leftIds, j < truth.length) ∧ (∀ j ∈ r.rightIds, j < truth.length) := by
    simpa [truth,ProducerAssignmentWord.dense_length] using valid
  obtain ⟨v,z,hv',hz,hflag,htruth,_,_,_⟩ :=
    ProducerLocalCheckLoop.command_eval truth rows eta gamma (projectState checkRegs checkStacks c) he hg hv ci
  let e := embedState checkRegs checkStacks c z
  have hf := eval_liftCommand_from_state ProducerLocalCheckLoop.command 11 3 checkRegs checkStacks c
    Function.injective_id checkStacks_inj hz
  have htrace := ha.seq (hb.seq (hc.seq (hf.seq (.base (.skip _)))))
  have hcopy : copyCost a = copyCost d := by
    unfold copyCost
    rw [ar 15 (by decide),ar 16 (by decide),ar 17 (by decide),ar 18 (by decide),ar 19 (by decide)]
  refine ⟨_,e,?_,htrace,?_,?_,?_⟩
  · unfold allowance
    rw [hcopy]
    omega
  · exact (embedState_register checkRegs checkStacks c z Function.injective_id 11).trans hflag
  · exact (embedState_stack checkRegs checkStacks c z checkStacks_inj 3).trans htruth
  · intro i hi
    have hh : e.stacks i = c.stacks i := by
      apply embedState_stack_frame
      rintro ⟨j,hj⟩
      have hlt : (checkStacks j).val < 15 := j.isLt
      rw [hj] at hlt
      omega
    have h0 : i ≠ 0 := by intro hh; subst i; omega
    have h1 : i ≠ 1 := by intro hh; subst i; omega
    have h3 : i ≠ 3 := by intro hh; subst i; omega
    exact hh.trans ((cf i h0 h1 h3).trans (bframe i hi))

/-- The flag is exactly the original prepared localChecks, not a
separate Boolean with an assumed relationship to the source. -/
theorem prepared_command_eval (p : GIR.Geography.Prepared) (axis color : Nat)
    (members bits : List Bool) (eta gamma : List Nat) (d : Data)
    (hlen : bits.length = members.countP id)
    (he : eta.length = p.blocks.length*p.keys.length)
    (hg : gamma.length = p.blocks.length*p.keys.length)
    (valid : ∀ r ∈ rows p axis color, (∀ j ∈ r.leftIds, j < members.length) ∧
      (∀ j ∈ r.rightIds, j < members.length))
    (h : Input members bits (rows p axis color) eta.reverse gamma.reverse d) :
    let truth := ProducerAssignmentWord.dense members bits
    ∃ t e, t ≤ allowance members truth (rows p axis color) eta.reverse gamma.reverse d ∧
      Eval command t d e ∧
      e.regs 11 = GIR.Geography.localChecks p
        (GIR.Geography.unpack p.keys.length p.blocks.length (eta.map Int.ofNat))
        (GIR.Geography.unpack p.keys.length p.blocks.length (gamma.map Int.ofNat))
        axis color (fun j => truth[j]!) ∧
      e.stacks 3 = truth ∧ (∀ i : Fin 20, 15 ≤ i.val → e.stacks i = d.stacks i) := by
  obtain ⟨t,e,ht,hr,hflag,htruth,hframe⟩ :=
    command_eval members bits (rows p axis color) eta.reverse gamma.reverse d hlen
      (by simpa [rows_length] using he) (by simpa [rows_length] using hg) valid h
  rw [ProducerLocalCheckBridge.prepared_allPass_eq p _ axis color eta gamma he hg] at hflag
  exact ⟨t,e,ht,hr,hflag,htruth,hframe⟩

#print axioms copyInputs_eval
#print axioms command_eval
#print axioms prepared_command_eval
end GIR.Complexity.ProducerAssignmentGuard
