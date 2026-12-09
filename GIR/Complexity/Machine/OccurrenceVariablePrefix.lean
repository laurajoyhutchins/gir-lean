import GIR.Complexity.Machine.OccurrenceCycleEmission

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

/-! Relocate the existing stable reversal and group scan with their
actual trace witnesses. Only the designated source and accumulator
ports change; untouched ports do not acquire implicit input data. -/
def moved (d : Data) (src dst : Fin 32) : Data :=
  ⟨readRegs d.regs 0 1 none,transferStacks src dst d.stacks⟩

theorem move_eval (d : Data) (src dst : Fin 32) (h : src ≠ dst) :
    Eval (move src dst) (3*(d.stacks src).length+3) d (moved d src dst) :=
  .call _ (ListRegisterProgram.transfer_run src dst 0 1 h (by decide) d.regs d.stacks)

open SubexpNormalizeProgram (reverseRecords_eval reverseRecords_budget)

set_option maxHeartbeats 3000000 in
theorem reverseAt_eval (ports : Fin 4 ↪ Fin 32) (d : Data)
    (records acc : List (List Bool)) (suffix : List Bool)
    (hsource : d.stacks (ports 0) = Encoding.encodeList id records++suffix)
    (hacc : d.stacks (ports 2) = Encoding.encodeList id acc)
    (hs : d.stacks (ports 3) = []) :
    ∃ t e, t ≤ 4+RecordPrograms.budget (fun bits => 5*bits.length+12) records ∧
      Eval (reverseRecordsAt ports) t d e ∧
      e.stacks = Function.update (Function.update d.stacks (ports 0) suffix)
        (ports 2) (Encoding.encodeList id (records.reverse++acc)) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 3 (by decide)
  let work := d.stacks (ports 1)
  let a := filterState (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
    (Encoding.encodeList id records++suffix) work (Encoding.encodeList id acc) []
  let b := filterState false true false suffix work
    (Encoding.encodeList id (records.reverse++acc)) []
  have ha : projectState reg ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact hsource
      · rfl
      · exact hacc
      · exact hs
  obtain ⟨t,ht,h⟩ := reverseRecords_eval records acc suffix work
    (d.regs (reg 0)) (d.regs (reg 1)) (d.regs (reg 2))
  have tr := compiled_halt_trace h 0 2
  change Trace SubexpNormalizeProgram.reverseRecordsProgram _
    (a.withPC (some SubexpNormalizeProgram.reverseRecordsProgram.entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg ports d b
  have he := eval_call_from_state SubexpNormalizeProgram.reverseRecordsProgram
    reg ports d reg.injective ports.injective tr
  refine ⟨t+1,e,by omega,he,?_,?_⟩
  · funext j
    by_cases h0 : j = ports 0
    · subst j
      rw [Function.update_of_ne (port_ne (by decide : (0 : Fin 4) ≠ 2)),
        Function.update_self]
      exact embedState_stack reg ports d b ports.injective 0
    by_cases h2 : j = ports 2
    · subst j
      rw [Function.update_self]
      exact embedState_stack reg ports d b ports.injective 2
    rw [Function.update_of_ne h2,Function.update_of_ne h0]
    by_cases h1 : j = ports 1
    · subst j
      exact embedState_stack reg ports d b ports.injective 1
    by_cases h3 : j = ports 3
    · subst j
      exact (embedState_stack reg ports d b ports.injective 3).trans hs.symm
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    fin_cases k
    · exact h0 hk.symm
    · exact h1 hk.symm
    · exact h2 hk.symm
    · exact h3 hk.symm
  · intro j hj
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

open OccurrenceGroupProducer (groupWords scanCost)

set_option maxHeartbeats 3000000 in
theorem groupProducer_eval (d : Data) (words : List (List Bool))
    (query : List Bool) (B : Nat)
    (hq : query.length ≤ B+1)
    (hw : ∀ w ∈ words, w.length ≤ B+1) (hl : words.length ≤ B)
    (hs : d.stacks 13 = Encoding.encodeList id words)
    (hquery : d.stacks 15 = query.reverse)
    (hindex : d.stacks 18 = Encoding.encodeNat 0)
    (hacc : d.stacks 19 = [false])
    (h14 : d.stacks 14 = []) (h16 : d.stacks 16 = [])
    (h17 : d.stacks 17 = []) (h20 : d.stacks 20 = []) :
    ∃ t e, t ≤ 150*(B+1)*words.length+3 ∧ Eval groupProducer t d e ∧
      e.stacks = Function.update
        (Function.update (Function.update d.stacks 13 []) 18
          (Encoding.encodeNat (2*words.length))) 19
        (Encoding.encodeList id (groupWords query words 0).reverse) ∧
      (∀ j : Fin 12, 8 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 8 (by decide)
  let rs := d.regs ∘ reg
  let a := OccurrenceGroupProducer.state rs (Encoding.encodeList id words)
    [] query.reverse [] [] (Encoding.encodeNat 0) [false] []
  have ha : projectState reg groupPorts d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · rfl
    · funext j; fin_cases j
      · exact hs
      · exact h14
      · exact hquery
      · exact h16
      · exact h17
      · exact hindex
      · exact hacc
      · exact h20
  obtain ⟨t,rf,ht,h⟩ := OccurrenceGroupProducer.scan_polynomial words query [] 0 rs []
    B hq hw (by omega)
  simp only [List.append_nil,Nat.zero_add] at h
  let b := OccurrenceGroupProducer.state rf [] [] query.reverse [] []
    (Encoding.encodeNat (2*words.length))
    (Encoding.encodeList id (groupWords query words 0).reverse) []
  have tr := compiled_halt_trace h 0 6
  change Trace (compiled OccurrenceGroupProducer.scan 0 6) _
    (a.withPC (some (compiled OccurrenceGroupProducer.scan 0 6).entry)) (b.withPC none) at tr
  rw [← ha] at tr
  let e := embedState reg groupPorts d b
  have he := eval_call_from_state (compiled OccurrenceGroupProducer.scan 0 6)
    reg groupPorts d reg.injective groupPorts.injective tr
  refine ⟨t+1,e,by omega,he,?_,?_⟩
  · funext j
    by_cases h13 : j = 13
    · subst j; simp only [Function.update_of_ne (by decide : (13 : Fin 32) ≠ 19),
        Function.update_of_ne (by decide : (13 : Fin 32) ≠ 18),Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 0
    by_cases h18 : j = 18
    · subst j; simp only [Function.update_of_ne (by decide : (18 : Fin 32) ≠ 19),Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 5
    by_cases h19 : j = 19
    · subst j; rw [Function.update_self]
      exact embedState_stack reg groupPorts d b groupPorts.injective 6
    rw [Function.update_of_ne h19,Function.update_of_ne h18,Function.update_of_ne h13]
    by_cases hin : ∃ k, groupPorts k = j
    · obtain ⟨k,rfl⟩ := hin
      rw [embedState_stack reg groupPorts d b groupPorts.injective]
      fin_cases k
      · exact False.elim (h13 rfl)
      · exact h14.symm
      · exact hquery.symm
      · exact h16.symm
      · exact h17.symm
      · exact False.elim (h18 rfl)
      · exact False.elim (h19 rfl)
      · exact h20.symm
    · exact embedState_stack_frame reg groupPorts d b j hin
  · intro j hj
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

/-- No selection can create extra occurrence records or words beyond
the width of the final visited index. -/
theorem groupWords_sizes (query : List Bool) (words : List (List Bool))
    (i B : Nat) (hi : i+words.length ≤ B) :
    (groupWords query words i).length ≤ words.length ∧
      ∀ w ∈ groupWords query words i, w.length ≤ 2*B+1 := by
  induction words generalizing i with
  | nil => simp [groupWords]
  | cons w ws ih =>
    have h := ih (i+1) (by simp only [List.length_cons] at hi; omega)
    by_cases hm : w = query
    · simp only [groupWords,hm,if_pos,List.length_cons,List.mem_cons]
      refine ⟨by omega,?_⟩
      intro u hu
      rcases hu with rfl | hu
      · rw [Encoding.length_encodeNat]
        simp only [List.length_cons] at hi
        omega
      · exact h.2 u hu
    · simp only [groupWords,hm,if_neg,List.length_cons]
      exact ⟨by omega,h.2⟩

theorem listLength_sum_le (words : List (List Bool)) (B : Nat)
    (h : ∀ w ∈ words, w.length ≤ B) :
    (words.map List.length).sum ≤ B*words.length := by
  induction words with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hh := ih (fun u hu => h u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem reverseCost_le (words : List (List Bool)) (B : Nat)
    (h : ∀ w ∈ words, w.length ≤ B) :
    4+RecordPrograms.budget (fun bits => 5*bits.length+12) words ≤
      4+(11*B+19)*words.length := by
  rw [reverseRecords_budget]
  have hs := listLength_sum_le words B h
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

/-- All transient variable-scan and cycle ports are empty at the outer
loop boundary. The original list and query live outside this region. -/
def variableScratch (d : Data) : Prop :=
  ∀ j : Fin 32, (13 ≤ j.val ∧ j.val ≤ 21) ∨ (23 ≤ j.val ∧ j.val ≤ 29) →
    d.stacks j = []

theorem variableScratch_group (d : Data) (h : variableScratch d) :
    groupScratch d := by
  intro j hj
  apply h
  right
  rcases hj with h|h|h|h|h|h|h <;> subst j <;> decide

def variablePrefix : Code :=
  sequence [copy 10 13 17, copy 12 17 29, move 17 15,
    seed 18, seed 19, groupProducer, clear 15, clear 18,
    seed 21, reverseRecordsAt groupReversePorts]

set_option maxHeartbeats 5000000 in
/-- Produce the actual selected group for the current runtime query.
This is the fixed prefix of visitVariable, not an assumed lookup.
It copies the original IDs, reverses a query copy, scans, clears
the scan ports, and restores selected records to forward order. -/
theorem variablePrefix_eval (d : Data) (words : List (List Bool)) (j B : Nat)
    (hj : j ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hs : variableScratch d) :
    ∃ t e, t ≤ 300*(B+1)*(words.length+1) ∧ Eval variablePrefix t d e ∧
      e.stacks = Function.update d.stacks 21
        (Encoding.encodeList id (groupWords (Encoding.encodeNat j) words 0)) ∧
      (∀ k : Fin 12, 8 ≤ k.val → e.regs k = d.regs k) := by
  let query := Encoding.encodeNat j
  let group := groupWords query words 0
  have hqlen : query.length ≤ B+1 := by simp [query]; omega
  have hsourceLen : (Encoding.encodeList id words).length ≤ 1+(2*(B+1)+2)*words.length :=
    Encoding.length_encodeList_upper id words (B+1) hw
  obtain ⟨hgl,hgw⟩ := groupWords_sizes query words 0 B (by omega)
  let a := copied d 10 13
  have ha := copy_eval d 10 13 17 (by decide) (by decide) (by decide) (hs 17 (by decide))
  let b := copied a 12 17
  have hb := copy_eval a 12 17 29 (by decide) (by decide) (by decide)
    (by simp [a,copied,copyStacks,hs 29 (by decide)])
  let c := moved b 17 15
  have hc := move_eval b 17 15 (by decide)
  let u := pushed c 18 false
  have hu := writeBit_eval c 18 false
  let v := pushed u 19 false
  have hv := writeBit_eval u 19 false
  have hv13 : v.stacks 13 = Encoding.encodeList id words := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,horig,hs 13 (by decide)]
  have hv15 : v.stacks 15 = query.reverse := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hq,query,
      hs 15 (by decide),hs 17 (by decide)]
  have hv18 : v.stacks 18 = Encoding.encodeNat 0 := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hs 18 (by decide),Encoding.encodeNat]
  have hv19 : v.stacks 19 = [false] := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,hs 19 (by decide)]
  have hvf (k : Fin 32) (h13 : k ≠ 13) (h17 : k ≠ 17) (h15 : k ≠ 15)
      (h18 : k ≠ 18) (h19 : k ≠ 19) : v.stacks k = d.stacks k := by
    simp [v,u,pushed,c,moved,transferStacks,b,a,copied,copyStacks,h13,h17,h15,h18,h19]
  have hv17 : v.stacks 17 = [] := by simp [v,u,pushed,c,moved,transferStacks]
  obtain ⟨t,w,ht,hwrun,hws,hwr⟩ := groupProducer_eval v words query B hqlen hw hl
    hv13 hv15 hv18 hv19
    (by rw [hvf 14 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 14 (by decide))
    (by rw [hvf 16 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 16 (by decide))
    hv17
    (by rw [hvf 20 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hs 20 (by decide))
  let x := cleared w 15
  let y := cleared x 18
  let z := pushed y 21 false
  have hx := clear_eval w 15
  have hy := clear_eval x 18
  have hz := writeBit_eval y 21 false
  have hz19 : z.stacks 19 = Encoding.encodeList id group.reverse := by simp [z,y,x,pushed,cleared,clearStacks,hws,group]
  have hz21 : z.stacks 21 = [false] := by
    simp [z,y,x,pushed,cleared,clearStacks,hws,hvf 21 (by decide) (by decide) (by decide) (by decide) (by decide),hs 21 (by decide)]
  have hz17 : z.stacks 17 = [] := by simp [z,y,x,pushed,cleared,clearStacks,hws,hv17]
  obtain ⟨tr,e,htr,he,hes,her⟩ := reverseAt_eval groupReversePorts z group.reverse [] []
    (by simpa only [List.append_nil] using hz19)
    hz21 hz17
  change e.stacks = Function.update (Function.update z.stacks 19 []) 21
    (Encoding.encodeList id (group.reverse.reverse++[])) at hes
  simp only [List.reverse_reverse,List.append_nil] at hes
  have hstack : e.stacks = Function.update d.stacks 21 (Encoding.encodeList id group) := by
    funext k
    by_cases h21 : k = 21
    · subst k; simp [hes]
    rw [Function.update_of_ne h21,hes,Function.update_of_ne h21]
    by_cases h19 : k = 19
    · subst k; simp [hs 19 (by decide)]
    by_cases h18 : k = 18
    · subst k; simp [z,y,pushed,cleared,clearStacks,hs 18 (by decide)]
    by_cases h15 : k = 15
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hs 15 (by decide)]
    by_cases h13 : k = 13
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hws,hs 13 (by decide)]
    by_cases h17 : k = 17
    · subst k; simp [z,y,x,pushed,cleared,clearStacks,hws,hv17,hs 17 (by decide)]
    simp [h19,z,y,x,pushed,cleared,clearStacks,hws,h21,h18,h15,h13,h17,
      hvf k h13 h17 h15 h18 h19]
  have hregs (k : Fin 12) (hk : 8 ≤ k.val) : e.regs k = d.regs k := by
    have h0 : k ≠ 0 := by intro h; subst k; omega
    have h1 : k ≠ 1 := by intro h; subst k; omega
    rw [her k (by omega)]
    simp [z,y,x,pushed,cleared,readRegs,h0,h1,hwr k hk,
      v,u,c,moved,b,a,copied]
  have h12 : a.stacks 12 = query := by simp [a,copied,copyStacks,hq,query]
  have hb17 : b.stacks 17 = query := by simp [b,copied,copyStacks,h12,a,hs 17 (by decide)]
  have hw15 : w.stacks 15 = query.reverse := by simp [hws,hv15]
  have hx18 : x.stacks 18 = Encoding.encodeNat (2*words.length) := by
    simp [x,cleared,clearStacks,hws]
  have hrev := reverseCost_le group.reverse (2*B+1)
    (by intro u hu; exact hgw u (by simpa using hu))
  simp only [List.length_reverse] at hrev
  have hall := ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hwrun.seq (hx.seq (hy.seq (hz.seq
    (he.seq (.base (.skip _)))))))))))
  refine ⟨_,e,?_,hall,hstack,hregs⟩
  rw [horig,h12,hb17,hw15,hx18]
  simp only [List.length_reverse,Encoding.length_encodeNat]
  have hgcost : (11*(2*B+1)+19)*group.length ≤ (11*(2*B+1)+19)*words.length :=
    Nat.mul_le_mul_left _ hgl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

#print axioms variablePrefix_eval


/-- Concatenation of fixed command lists preserves the actual execution
and its exact step sum. This avoids recompiling or changing visitVariable
merely to accommodate the proof's grouping. -/

end GIR.Complexity.OccurrenceReductionMachine
