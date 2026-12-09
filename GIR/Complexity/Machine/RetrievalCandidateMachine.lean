import GIR.Complexity.Machine.AddressMismatch
import GIR.Complexity.Machine.PhysicalRetrievalFactor
import GIR.Complexity.Machine.RetrievalSelection
import GIR.Complexity.Machine.RetrievalCursorReload
import GIR.Complexity.Machine.AdviceContributionMachine

/-! Connect actual address comparison and selection to the existing
physical retrieval producer. The producer's real port 22 receives the
reverse mismatch cursor. A measured preserving reverse-copy supplies
axis selection; its output goes to the producer's actual active register.
Assignment bit lookup and reload of the original mask/cutoff archives
remain caller operations. -/
namespace GIR.Complexity.RetrievalCandidateMachine
open GIR.Algebra GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding

abbrev Data := StructuredProgram.State 34 36
abbrev Code := Cmd 34 36

def producerRegs : Fin 21 → Fin 34 := Fin.castAdd 13
def producerStacks : Fin 26 → Fin 36 := Fin.castAdd 10
def addressRegs : Fin 8 → Fin 34 := ![21,22,23,24,25,26,27,28]
def addressStacks : Fin 7 → Fin 36 := ![22,26,27,28,29,30,31]
def selectionRegs : Fin 6 → Fin 34 := ![29,30,20,31,32,33]
def selectionStacks : Fin 2 → Fin 36 := ![32,33]
theorem producerRegs_inj : Function.Injective producerRegs := Fin.castAdd_injective 21 13
theorem producerStacks_inj : Function.Injective producerStacks := Fin.castAdd_injective 26 10
theorem addressRegs_inj : Function.Injective addressRegs := by decide
theorem addressStacks_inj : Function.Injective addressStacks := by decide
theorem selectionRegs_inj : Function.Injective selectionRegs := by decide
theorem selectionStacks_inj : Function.Injective selectionStacks := by decide

def view (a : Data) := projectState producerRegs producerStacks a
def compare : Code := liftCommand AddressMismatch.command 5 0 addressRegs addressStacks
def copyCursor : Code := RetrievalCursorReload.reverseCopy 22 33 34 35 29 30
def select : Code := liftCommand (.base RetrievalSelection.command) 0 1 selectionRegs selectionStacks
def clearCursor : Code := .call (StackRoutines.clearProgram 33 29 30)
def produce : Code := liftCommand PhysicalRetrievalFactor.command 5 24 producerRegs producerStacks
def prepare : Code := .seq compare (.seq copyCursor (.seq select clearCursor))
def command : Code := .seq prepare produce

theorem address_reg_frame (a : Data) (b : AddressMismatch.Data) (i : Fin 34)
    (hi : i.val < 21 ∨ 29 ≤ i.val) :
    (embedState addressRegs addressStacks a b).regs i = a.regs i := by
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  have h : 21 ≤ (addressRegs j).val ∧ (addressRegs j).val < 29 := by fin_cases j <;> decide
  rw [hj] at h
  omega

theorem address_stack_frame (a : Data) (b : AddressMismatch.Data) (i : Fin 36)
    (hi : i.val < 26 ∨ 32 ≤ i.val) (h22 : i ≠ 22) :
    (embedState addressRegs addressStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  fin_cases j
  · exact h22 hj.symm
  all_goals have h := congrArg Fin.val hj
            simp [addressStacks] at h
            omega

theorem selection_reg_frame (a : Data) (b : RetrievalSelection.Data) (i : Fin 34)
    (hi : i.val < 20) :
    (embedState selectionRegs selectionStacks a b).regs i = a.regs i := by
  apply embedState_register_frame
  rintro ⟨j,hj⟩
  have h : 20 ≤ (selectionRegs j).val := by fin_cases j <;> decide
  rw [hj] at h
  omega

theorem selection_stack_frame (a : Data) (b : RetrievalSelection.Data) (i : Fin 36)
    (hi : i.val < 26) :
    (embedState selectionRegs selectionStacks a b).stacks i = a.stacks i := by
  apply embedState_stack_frame
  rintro ⟨j,hj⟩
  have h : 32 ≤ (selectionStacks j).val := by fin_cases j <;> decide
  rw [hj] at h
  omega

theorem prepare_eval (a : Data) (xs ys : List Nat) (axis : Nat) (remote assignment : Bool)
    (hlen : xs.length = ys.length)
    (haxis : axis < (PhysicalRetrievalFactor.mismatchBits xs ys).length)
    (ha : AddressMismatch.ready (projectState addressRegs addressStacks a) xs ys [])
    (h32 : a.stacks 32 = List.replicate axis true)
    (h33 : a.stacks 33 = []) (h34 : a.stacks 34 = []) (h35 : a.stacks 35 = [])
    (hr : a.regs 32 = remote) (hx : a.regs 33 = assignment) :
    let bs := PhysicalRetrievalFactor.mismatchBits xs ys
    ∃ n b, Eval prepare n a b ∧
      n ≤ AddressMismatch.allowance xs ys+12*bs.length+4*axis+31 ∧
      b.stacks 22 = bs.reverse ∧
      b.regs 20 = (decide (bs[axis]! = remote) && assignment) ∧
      (∀ i : Fin 26, i ≠ 22 → (view b).stacks i = (view a).stacks i) ∧
      (∀ i : Fin 21, i ≠ 20 → (view b).regs i = (view a).regs i) ∧
      (∀ i : Fin 36, 26 ≤ i.val → b.stacks i = []) ∧
      b.regs 32 = a.regs 32 := by
  let bs := PhysicalRetrievalFactor.mismatchBits xs ys
  obtain ⟨n,w,hw,hn,hw0,hwclean⟩ :=
    AddressMismatch.command_eval (projectState addressRegs addressStacks a) xs ys hlen ha
  let c := embedState addressRegs addressStacks a w
  have hc := eval_liftCommand_from_state AddressMismatch.command 5 0 addressRegs addressStacks
    a addressRegs_inj addressStacks_inj hw
  have hc22 : c.stacks 22 = bs.reverse :=
    (embedState_stack addressRegs addressStacks a w addressStacks_inj 0).trans hw0
  have hc32 : c.stacks 32 = List.replicate axis true :=
    (address_stack_frame a w 32 (Or.inr (by decide)) (by decide)).trans h32
  have hc33 : c.stacks 33 = [] :=
    (address_stack_frame a w 33 (Or.inr (by decide)) (by decide)).trans h33
  have hc34 : c.stacks 34 = [] :=
    (address_stack_frame a w 34 (Or.inr (by decide)) (by decide)).trans h34
  have hc35 : c.stacks 35 = [] :=
    (address_stack_frame a w 35 (Or.inr (by decide)) (by decide)).trans h35
  obtain ⟨d,hd,hds,hdr⟩ := RetrievalCursorReload.reverseCopy_eval
    (22 : Fin 36) 33 34 35 (29 : Fin 34) 30
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) c hc34
  have hdtime : Eval copyCursor (10*bs.length+14) c d := by
    simpa [copyCursor,hc35,hc33,hc22,Nat.add_assoc] using hd
  have hd33 : d.stacks 33 = bs := by simp [hds,hc22]
  have hd32 : d.stacks 32 = List.replicate axis true := by simp [hds,hc32]
  have hd22 : d.stacks 22 = bs.reverse := by simp [hds,hc22]
  let r := d.regs ∘ selectionRegs
  have hview : projectState selectionRegs selectionStacks d =
      RetrievalSelection.state r (List.replicate axis true) bs := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext i; fin_cases i <;> first | exact hd32 | exact hd33
  have hr4 : r 4 = remote := by
    change d.regs 32 = _
    rw [hdr,StackRoutines.readRegs_frame _ _ _ _ _ (by decide) (by decide)]
    exact (address_reg_frame a w 32 (Or.inr (by decide))).trans hr
  have hr5 : r 5 = assignment := by
    change d.regs 33 = _
    rw [hdr,StackRoutines.readRegs_frame _ _ _ _ _ (by decide) (by decide)]
    exact (address_reg_frame a w 33 (Or.inr (by decide))).trans hx
  obtain ⟨q,hq,hqsel,hq0,hq1,hq4,_⟩ := RetrievalSelection.command_eval r axis bs haxis
  have hq' : Eval (.base RetrievalSelection.command) (4*axis+6)
      (projectState selectionRegs selectionStacks d) q := by
    rw [hview]; exact .base hq
  let e := embedState selectionRegs selectionStacks d q
  have he := eval_liftCommand_from_state (.base RetrievalSelection.command) 0 1
    selectionRegs selectionStacks d selectionRegs_inj selectionStacks_inj hq'
  have he33 : e.stacks 33 = bs.drop (axis+1) :=
    (embedState_stack selectionRegs selectionStacks d q selectionStacks_inj 1).trans hq1
  let b : Data := ⟨readRegs e.regs 29 30 none,StackRoutines.clearStacks 33 e.stacks⟩
  have hb : Eval clearCursor (2*(e.stacks 33).length+3) e b :=
    .call _ (ListRegisterProgram.clear_run 33 29 30 e.regs e.stacks)
  have hlen' : (e.stacks 33).length ≤ bs.length := by rw [he33]; simp
  have hframestack (i : Fin 36) (hi : i.val < 26) :
      b.stacks i = d.stacks i := by
    have hne : i ≠ 33 := by intro h; rw [h] at hi; omega
    exact (StackRoutines.clearStacks_frame 33 i e.stacks hne).trans
      (selection_stack_frame d q i hi)
  refine ⟨_,b,hc.seq (hdtime.seq (he.seq hb)),?_,?_,?_,?_,?_,?_,?_⟩
  · change (n+1)+((10*bs.length+14)+((4*axis+6+1)+(2*(e.stacks 33).length+3))) ≤ AddressMismatch.allowance xs ys+12*bs.length+4*axis+31
    omega
  · exact (hframestack 22 (by decide)).trans hd22
  · change readRegs e.regs 29 30 none 20 = _
    rw [StackRoutines.readRegs_frame _ _ _ _ _ (by decide) (by decide)]
    change e.regs (selectionRegs 2) = _
    rw [embedState_register selectionRegs selectionStacks d q selectionRegs_inj 2,
      hqsel,hr4,hr5]
  · intro i hi
    change b.stacks (producerStacks i) = a.stacks (producerStacks i)
    have hlt : (producerStacks i).val < 26 := i.isLt
    have hne : producerStacks i ≠ 22 := by
      intro h
      exact hi (producerStacks_inj (show producerStacks i = producerStacks 22 from h))
    rw [hframestack _ hlt,hds]
    have h33' : producerStacks i ≠ 33 := by intro h; rw [h] at hlt; omega
    have h35' : producerStacks i ≠ 35 := by intro h; rw [h] at hlt; omega
    simp only [Function.update_of_ne h33',Function.update_of_ne h35']
    exact address_stack_frame a w _ (Or.inl hlt) hne
  · intro i hi
    have hlt : (producerRegs i).val < 20 := by
      change i.val < 20
      have hne : i.val ≠ 20 := fun h => hi (Fin.ext h)
      omega
    have h29 : producerRegs i ≠ 29 := by intro h; rw [h] at hlt; omega
    have h30 : producerRegs i ≠ 30 := by intro h; rw [h] at hlt; omega
    change readRegs e.regs 29 30 none (producerRegs i) = a.regs (producerRegs i)
    rw [StackRoutines.readRegs_frame _ _ _ _ _ h29 h30,
      selection_reg_frame d q _ hlt,hdr,
      StackRoutines.readRegs_frame _ _ _ _ _ h29 h30]
    exact address_reg_frame a w _ (Or.inl (by omega))
  · intro i hi
    have hcases : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨
        i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    have frame (j : Fin 36) (hj32 : j ≠ 32) (hj33 : j ≠ 33) :
        b.stacks j = d.stacks j := by
      rw [show b.stacks j = e.stacks j from
        StackRoutines.clearStacks_frame 33 j e.stacks hj33]
      apply embedState_stack_frame
      rintro ⟨k,hk⟩
      fin_cases k
      · exact hj32 hk.symm
      · exact hj33 hk.symm
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [frame 26 (by decide) (by decide),hds]
      change c.stacks (addressStacks 1) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 1).trans (hwclean 1 (by decide))
    · rw [frame 27 (by decide) (by decide),hds]
      change c.stacks (addressStacks 2) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 2).trans (hwclean 2 (by decide))
    · rw [frame 28 (by decide) (by decide),hds]
      change c.stacks (addressStacks 3) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 3).trans (hwclean 3 (by decide))
    · rw [frame 29 (by decide) (by decide),hds]
      change c.stacks (addressStacks 4) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 4).trans (hwclean 4 (by decide))
    · rw [frame 30 (by decide) (by decide),hds]
      change c.stacks (addressStacks 5) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 5).trans (hwclean 5 (by decide))
    · rw [frame 31 (by decide) (by decide),hds]
      change c.stacks (addressStacks 6) = []
      exact (embedState_stack addressRegs addressStacks a w addressStacks_inj 6).trans (hwclean 6 (by decide))
    · exact (StackRoutines.clearStacks_frame 33 32 e.stacks (by decide)).trans
        ((embedState_stack selectionRegs selectionStacks d q selectionStacks_inj 0).trans hq0)
    · exact StackRoutines.clearStacks_src 33 e.stacks
    · rw [frame 34 (by decide) (by decide),hds]
      simpa using hc34
    · rw [frame 35 (by decide) (by decide),hds]
      simp

  · change readRegs e.regs 29 30 none 32 = a.regs 32
    rw [StackRoutines.readRegs_frame _ _ _ _ _ (by decide) (by decide)]
    change e.regs (selectionRegs 4) = a.regs 32
    rw [embedState_register selectionRegs selectionStacks d q selectionRegs_inj 4]
    exact hq4.trans (hr4.trans hr.symm)

/-- One admitted candidate, starting from physical canonical addresses
rather than a supplied mismatch vector or selection flag. -/
theorem command_eval (a : Data) (rs : Fin 8 → Bool) (s t : Mask) (d : Nat)
    (hl : s.length = t.length) (xs ys : List Nat) (axis : Nat) (remote assignment : Bool)
    (hlen : xs.length = ys.length)
    (haxis : axis < (PhysicalRetrievalFactor.mismatchBits xs ys).length)
    (ha : AddressMismatch.ready (projectState addressRegs addressStacks a) xs ys [])
    (h32 : a.stacks 32 = List.replicate axis true)
    (h33 : a.stacks 33 = []) (h34 : a.stacks 34 = []) (h35 : a.stacks 35 = [])
    (hr : a.regs 32 = remote) (hx : a.regs 33 = assignment)
    (ht : PhysicalRetrievalFactor.termView (view a) = RetrievalTerm.initial rs s t d [])
    (acc : List (List Bool)) (h23 : a.stacks 23 = [])
    (h24 : a.stacks 24 = encodeRecords acc) (h25 : a.stacks 25 = []) :
    let bs := PhysicalRetrievalFactor.mismatchBits xs ys
    let c := GIR.Linear.coefficient s t d
    let payload := (termWords binaryNat (GIR.Geography.mismatches xs ys,c)).payload
    ∃ n b, Eval command n a b ∧
      n ≤ AddressMismatch.allowance xs ys+2700*(s.length+2)^3+
        21*bs.length+4*axis+8*payload.length+55 ∧
      b.stacks 24 = encodeRecords
        (RetrievalFactorEmission.consIf
          (decide (c ≠ 0) && (decide (bs[axis]! = remote) && assignment)) payload acc) ∧
      b.stacks 21 = [] ∧ b.stacks 22 = [] ∧ b.stacks 23 = [] ∧ b.stacks 25 = [] ∧
      (∀ i : Fin 36, 26 ≤ i.val → b.stacks i = []) ∧
      b.regs 32 = a.regs 32 := by
  let bs := PhysicalRetrievalFactor.mismatchBits xs ys
  let c := GIR.Linear.coefficient s t d
  let payload := (termWords binaryNat (GIR.Geography.mismatches xs ys,c)).payload
  obtain ⟨n,p,hp,hn,hp22,hp20,hps,hpr,hpc,hpRemote⟩ :=
    prepare_eval a xs ys axis remote assignment hlen haxis ha h32 h33 h34 h35 hr hx
  have ht' : PhysicalRetrievalFactor.termView (view p) = RetrievalTerm.initial rs s t d [] := by
    rw [← ht]
    apply congrArg₂ StructuredProgram.State.mk
    · funext i
      change (view p).regs (PhysicalRetrievalFactor.termRegs i) =
        (view a).regs (PhysicalRetrievalFactor.termRegs i)
      apply hpr
      intro h
      have hlt : (PhysicalRetrievalFactor.termRegs i).val < 16 := i.isLt
      rw [h] at hlt
      omega
    · funext i
      change (view p).stacks (PhysicalRetrievalFactor.termStacks i) =
        (view a).stacks (PhysicalRetrievalFactor.termStacks i)
      apply hps
      intro h
      have hlt : (PhysicalRetrievalFactor.termStacks i).val < 22 := i.isLt
      rw [h] at hlt
      omega
  obtain ⟨m,q,hm,hq,hq24,hq21,hq22,hq23,hq25⟩ :=
    PhysicalRetrievalFactor.command_eval (view p) rs s t d hl bs
      (decide (bs[axis]! = remote) && assignment) acc ht' hp22 hp20
      ((hps 23 (by decide)).trans h23) ((hps 24 (by decide)).trans h24)
      ((hps 25 (by decide)).trans h25)
  have hkey : bs.map RetrievalCoordinates.degree = GIR.Geography.mismatches xs ys :=
    PhysicalRetrievalFactor.mismatch_degree xs ys
  rw [hkey] at hm hq24
  let b := embedState producerRegs producerStacks p q
  have hb := eval_liftCommand_from_state PhysicalRetrievalFactor.command 5 24
    producerRegs producerStacks p producerRegs_inj producerStacks_inj hq
  refine ⟨n+(m+1),b,hp.seq hb,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change n+(m+1) ≤ AddressMismatch.allowance xs ys+2700*(s.length+2)^3+21*bs.length+4*axis+8*payload.length+55
    change n ≤ AddressMismatch.allowance xs ys+12*bs.length+4*axis+31 at hn
    change m ≤ 2700*(s.length+2)^3+9*bs.length+8*payload.length+23 at hm
    omega
  · exact (embedState_stack producerRegs producerStacks p q producerStacks_inj 24).trans hq24
  · exact (embedState_stack producerRegs producerStacks p q producerStacks_inj 21).trans hq21
  · exact (embedState_stack producerRegs producerStacks p q producerStacks_inj 22).trans hq22
  · exact (embedState_stack producerRegs producerStacks p q producerStacks_inj 23).trans hq23
  · exact (embedState_stack producerRegs producerStacks p q producerStacks_inj 25).trans hq25
  · intro i hi
    have hne : ¬ ∃ j, producerStacks j = i := by
      rintro ⟨j,hj⟩
      have hj' : (producerStacks j).val < 26 := j.isLt
      rw [hj] at hj'
      omega
    exact (embedState_stack_frame producerRegs producerStacks p q i hne).trans (hpc i hi)

  · exact (embedState_register_frame producerRegs producerStacks p q 32 (by decide)).trans
      hpRemote

#print axioms command_eval

#print axioms prepare_eval
end GIR.Complexity.RetrievalCandidateMachine
