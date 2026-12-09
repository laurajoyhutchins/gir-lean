import GIR.Complexity.Representation.BatchRecordModel
import GIR.Complexity.Machine.TermMachine
import GIR.Complexity.Machine.IndexedRecordTraversal
import OAI.Algorithms.SubexponentialSAT.BitProgramSpace

/-! Whole-polynomial execution: the width bound uses the absolute mass of
all remaining terms, so it is preserved as each record is consumed. -/
namespace GIR.Complexity.PolynomialMachine
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls BinaryArithmetic ProgramEncoding
open TermHeaderMachine (Data Code)
open TermContributionMachine (totals)

private theorem eval_unique {r s : Nat} [NeZero s] {c : Cmd r s} {a b e : State r s} {t u : Nat}
    (h : Eval c t a b) (g : Eval c u a e) : b = e := by
  have h1 := compiled_halt_trace h 0 0
  have h2 := compiled_halt_trace g 0 0
  have h3 := Computation.RunsIn.terminal_unique ⟨_,le_rfl,h1⟩ ⟨_,le_rfl,h2⟩
    (step_none _ _ rfl) (step_none _ _ rfl)
  exact congrArg StructuredProgram.State.ofCfg h3

def localCanonical (d : GeographicAccumulator.Data) : Prop :=
  d.stacks 0 = binaryNat (CounterPrograms.value (d.stacks 0)) ∧
  d.stacks 1 = binaryNat (CounterPrograms.value (d.stacks 1))

theorem accumulator_canonical {d e : GeographicAccumulator.Data} {t : Nat}
    (h : Eval GeographicAccumulator.command t d e) (hc : d.stacks 3 = [])
    (hi : localCanonical d) : localCanonical e := by
  cases hs : d.regs 7 with
  | false =>
    obtain ⟨u,b,he,_,h0,h1,_,_⟩ := GeographicAccumulator.callBucket_eval false d hc
    have hb : Eval GeographicAccumulator.command (u+1) d b := .ite_false hs he
    have eq := eval_unique h hb
    subst e
    change b.stacks 0 = _ at h0
    change b.stacks 1 = d.stacks 1 at h1
    exact ⟨by rw [h0,GeographicAccumulator.binaryNat_value],by rw [h1]; exact hi.2⟩
  | true =>
    obtain ⟨u,b,he,_,h1,h0,_,_⟩ := GeographicAccumulator.callBucket_eval true d hc
    have hb : Eval GeographicAccumulator.command (u+1) d b := .ite_true hs he
    have eq := eval_unique h hb
    subst e
    change b.stacks 1 = _ at h1
    change b.stacks 0 = d.stacks 0 at h0
    exact ⟨by rw [h0]; exact hi.1,by rw [h1,GeographicAccumulator.binaryNat_value]⟩

def canonical (d : Data) : Prop := localCanonical (TermContributionMachine.restrict d)

theorem canonical_iff (d : Data) : canonical d ↔
    d.stacks 7 = binaryNat (totals d).positive ∧ d.stacks 8 = binaryNat (totals d).negative := Iff.rfl

theorem canonical_frame (d e : Data) (h7 : e.stacks 7 = d.stacks 7) (h8 : e.stacks 8 = d.stacks 8)
    (h : canonical d) : canonical e := by
  unfold canonical localCanonical TermContributionMachine.restrict at *
  change e.stacks 7 = binaryNat (CounterPrograms.value (e.stacks 7)) ∧
    e.stacks 8 = binaryNat (CounterPrograms.value (e.stacks 8))
  rw [h7,h8]
  exact h

theorem contribution_canonical {d e : Data} {t : Nat}
    (h : Eval TermContributionMachine.command t d e) (hc : d.stacks 9 = [])
    (hi : canonical d) : canonical e := by
  cases hf : d.regs 11 with
  | false =>
    let b : Data := ⟨readRegs d.regs 0 1 none,StackRoutines.clearStacks 4 d.stacks⟩
    have he : Eval TermContributionMachine.skipUnowned (2*(d.stacks 4).length+3) d b :=
      .call _ (ListRegisterProgram.clear_run 4 0 1 d.regs d.stacks)
    have hb : Eval TermContributionMachine.command (2*(d.stacks 4).length+3+1) d b := .ite_false hf he
    have eq := eval_unique h hb
    subst e
    apply canonical_frame d b _ _ hi <;> simp [b,StackRoutines.clearStacks]
  | true =>
    open TermContributionMachine in
    let a := restrict d
    have ha : a.stacks 3 = [] := hc
    obtain ⟨u,b,he,_,_,_,_⟩ := GeographicAccumulator.command_eval a ha
    have hb := accumulator_canonical he ha hi
    let z := embedState regs stackMap d b
    have hstart : embedState regs stackMap d a = d := by
      apply embedState_eq_of_ports regs stackMap d d a regs_injective stacks_injective <;> intros <;> rfl
    have hcall := eval_call_lifted GeographicAccumulator.program regs stackMap d regs_injective stacks_injective
      (compiled_halt_trace he 0 0)
    change Eval addOwned (u+1) (embedState regs stackMap d a) z at hcall
    rw [hstart] at hcall
    have hz : Eval command (u+1+1) d z := .ite_true hf hcall
    have eq := eval_unique h hz
    subst e
    have hlocal : restrict z = b := by
      apply congrArg₂ StructuredProgram.State.mk
      · funext i; exact embedState_register regs stackMap d b regs_injective i
      · funext i; exact embedState_stack regs stackMap d b stacks_injective i
    unfold canonical
    rwa [hlocal]

/-- Canonicality holds for the actual term trace, independently of which
witness the measured execution theorem returns. -/
theorem term_canonical (cap : List Bool) (axis : Nat) (w : TermWords) (d e : Data) (t : Nat)
    (h : Eval TermMachine.command t d e) (hr : TermMachine.ready cap axis d)
    (hp : d.stacks 1 = w.payload.reverse) (hi : canonical d) : canonical e := by
  obtain ⟨a,ha,_,ha1,ha2,ha3,_,haSt,_⟩ := TermHeaderMachine.command_eval w d hp
    (hr.2.2 2 (by decide)) (hr.2.2 3 (by decide)) (hr.2.2 4 (by decide))
  have haInv : OwnerCursorMachine.invariant cap a := by
    change a.stacks 5 = cap ∧ a.stacks 1 = [] ∧ a.stacks 10 = [] ∧ a.stacks 11 = []
    refine ⟨(haSt 5 (by decide) (by decide) (by decide) (by decide)).trans hr.1,ha1,?_,?_⟩
    · exact (haSt 10 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 10 (by decide))
    · exact (haSt 11 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 11 (by decide))
  have haAxis : (a.stacks 6).length = axis+1 := by rw [haSt 6 (by decide) (by decide) (by decide) (by decide),hr.2.1]
  have ha9 := (haSt 9 (by decide) (by decide) (by decide) (by decide)).trans (hr.2.2 9 (by decide))
  obtain ⟨tb,b,hb,_,_,_,_,_,hb9,hbSt,_⟩ := OwnerCursorMachine.command_eval cap axis w.coordinates a haInv haAxis ha2 ha3 ha9
  obtain ⟨tc,z,hc,_,_,_,_,_,_⟩ := TermContributionMachine.command_eval b hb9
  have hbCan := canonical_frame a b (hbSt 7 (by decide)) (hbSt 8 (by decide))
    (canonical_frame d a (haSt 7 (by decide) (by decide) (by decide) (by decide))
      (haSt 8 (by decide) (by decide) (by decide) (by decide)) hi)
  have hz : Eval TermMachine.command _ d z := ha.seq (hb.seq hc)
  rw [eval_unique h hz]
  exact contribution_canonical hc hb9 hbCan

def ports : RecordPrograms.Ports 16 12 where
  tag := 13
  present := 14
  found := 15
  source := 0
  payload := 1
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def command : Code := RecordPrograms.iterate ports TermMachine.command

def bounded (cap : List Bool) (axis K : Nat) (ws : List TermWords) (d : Data) : Prop :=
  TermMachine.ready cap axis d ∧ canonical d ∧ mass (totals d)+remainingMass ws ≤ 2^K

theorem bucket_width (cap : List Bool) (axis K : Nat) (ws : List TermWords) (d : Data)
    (h : bounded cap axis K ws d) : max (d.stacks 7).length (d.stacks 8).length ≤ K+1 := by
  have h0 : (totals d).positive ≤ 2^K := by have := h.2.2; unfold mass at this; omega
  have h1 : (totals d).negative ≤ 2^K := by have := h.2.2; unfold mass at this; omega
  obtain ⟨h7,h8⟩ := (canonical_iff d).mp h.2.1
  rw [h7,h8]
  exact max_le (binaryNat_length_le h0) (binaryNat_length_le h1)

theorem state_bounded (cap : List Bool) (axis K : Nat) (ws : List TermWords) (d : Data)
    (h : bounded cap axis K ws d) (v pr f : Bool) (src out : List Bool) :
    bounded cap axis K ws (RecordPrograms.state ports d v pr f src out) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h5,h6,hclean⟩ := h.1
    refine ⟨?_,?_,?_⟩
    · simpa [RecordPrograms.state,ports] using h5
    · simpa [RecordPrograms.state,ports] using h6
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [RecordPrograms.state,ports] using hclean _ (by decide)
  · apply canonical_frame d _ _ _ h.2.1 <;> simp [RecordPrograms.state,ports]
  · simpa [mass,totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,
      GeographicAccumulator.totals,Function.comp_def,RecordPrograms.state,ports] using h.2.2

theorem state_totals (d : Data) (v pr f : Bool) (src out : List Bool) :
    totals (RecordPrograms.state ports d v pr f src out) = totals d := by
  simp [totals,TermContributionMachine.restrict,TermContributionMachine.stackMap,
    GeographicAccumulator.totals,Function.comp_def,RecordPrograms.state,ports]

theorem term_mass_step (cap axis : Nat) (w : TermWords) (a b : SignedTotals)
    (h : termStep cap axis a w.payload = some b) : mass b ≤ mass a+w.term.2.natAbs := by
  rw [termStep_payload] at h
  cases hf : ownerScan cap axis w.term.1 with
  | false => simp [hf] at h; subst b; omega
  | true =>
    simp [hf] at h
    subst b
    unfold mass SignedTotals.addInt
    rw [SignedTotals.push_mass]

/-- Instantiate one real callback with a decreasing remaining mass bound. -/
theorem callback_eval (cap : List Bool) (axis K : Nat) (w : TermWords) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K (w::ws) base) (tail : List Bool) :
    ∃ t next, t ≤ TermMachine.cost cap axis w (K+1) ∧ bounded cap axis K ws next ∧
      termStep (toNat cap) axis (totals base) w.payload = some (totals next) ∧
      Eval TermMachine.command t
        (RecordPrograms.state ports base false true false tail w.payload.reverse)
        (RecordPrograms.state ports next false true false tail []) := by
  let d := RecordPrograms.state ports base false true false tail w.payload.reverse
  have hd := state_bounded cap axis K (w::ws) base h false true false tail w.payload.reverse
  have hp : d.stacks 1 = w.payload.reverse := by simp [d,ports,RecordPrograms.state]
  obtain ⟨t,e,he,ht,hv,hr,h1,h0,hreg⟩ := TermMachine.command_eval cap axis w d hd.1 hp
  have hc := term_canonical cap axis w d e t he hd.1 hp hd.2.1
  have hm := term_mass_step (toNat cap) axis w (totals d) (totals e) hv
  have hbound : bounded cap axis K ws e := by
    refine ⟨hr,hc,?_⟩
    have h' := hd.2.2
    change mass (totals d)+ (w.term.2.natAbs+remainingMass ws) ≤ 2^K at h'
    omega
  have hwidth := bucket_width cap axis K (w::ws) d hd
  have hcost : TermMachine.cost cap axis w (max (d.stacks 7).length (d.stacks 8).length) ≤ TermMachine.cost cap axis w (K+1) := by
    unfold TermMachine.cost
    have hmax : max (max (d.stacks 7).length (d.stacks 8).length) w.magnitude.length ≤ max (K+1) w.magnitude.length := by omega
    omega
  have hout : RecordPrograms.state ports e false true false tail [] = e := by
    apply RecordPrograms.state_eq_self
    · change e.regs 13 = false; rw [hreg 13 (by decide)]; simp [d,ports,RecordPrograms.state]
    · change e.regs 14 = true; rw [hreg 14 (by decide)]; simp [d,ports,RecordPrograms.state]
    · change e.regs 15 = false; rw [hreg 15 (by decide)]; simp [d,ports,RecordPrograms.state]
    · change e.stacks 0 = tail; rw [h0]; simp [d,ports,RecordPrograms.state]
    · exact h1
  refine ⟨t,e,ht.trans hcost,hbound,?_,?_⟩
  · simpa only [d,state_totals] using hv
  · rw [hout]; exact he

/-- The existing record loop, with a remaining-list indexed invariant.
Each iteration reduces the mass still available to subsequent callbacks. -/
/-- Only the persistent cap, axis cursor and two magnitude buckets
remain outside the overwritten record ports at a loop boundary. -/
theorem workspace_bits_le (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (d : Data) (h : bounded cap axis K ws d) :
    stackBits (IndexedRecordTraversal.workspace ports d).stacks ≤
      cap.length+(axis+1)+2*(K+1) := by
  obtain ⟨h5,h6,hclean⟩ := h.1
  have hwidth := bucket_width cap axis K ws d h
  have h7 : (d.stacks 7).length ≤ K+1 := (Nat.le_max_left _ _).trans hwidth
  have h8 : (d.stacks 8).length ≤ K+1 := (Nat.le_max_right _ _).trans hwidth
  have h2 := hclean 2 (by decide)
  have h3 := hclean 3 (by decide)
  have h4 := hclean 4 (by decide)
  have h9 := hclean 9 (by decide)
  have h10 := hclean 10 (by decide)
  have h11 := hclean 11 (by decide)
  simp [stackBits,Fin.sum_univ_succ,IndexedRecordTraversal.workspace,RecordPrograms.state,
    ports,h2,h3,h4,h5,h6,h9,h10,h11]
  omega

/-- Exact polynomial scan, with peak space charged to the largest visit
rather than the sum of all term callback times. -/
theorem loop_peak_eval (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K ws base) (suffix : List Bool) :
    let C := IndexedRecordTraversal.peakVisit TermWords.payload (fun w => TermMachine.cost cap axis w (K+1)) ws
    let S := cap.length+(axis+1)+2*(K+1)+(Encoding.encodeList id (ws.map TermWords.payload)).length+suffix.length+C
    ∃ t next, t ≤ 1+budget cap axis K ws ∧ bounded cap axis K [] next ∧
      totals next = ownedScanFold (toNat cap) axis (ws.map TermWords.term) (totals base) ∧
      ProducerControl.PeakEval S (RecordPrograms.loop ports TermMachine.command) t
        (RecordPrograms.afterTag ports base (ws.map TermWords.payload) suffix)
        (RecordPrograms.state ports next false true false suffix []) := by
  dsimp only
  let update := fun (a : SignedTotals) (w : TermWords) =>
    if ownerScan (toNat cap) axis w.term.1 then a.addInt w.term.2 else a
  let cost := fun w : TermWords => TermMachine.cost cap axis w (K+1)
  have contract : IndexedRecordTraversal.FoldContract ports TermMachine.command
      TermWords.payload cost (bounded cap axis K) totals update suffix := by
    intro w rest a ha
    let tail := Encoding.encodeList id (rest.map TermWords.payload) ++ suffix
    obtain ⟨n,middle,hn,hm,hv,hcallback⟩ :=
      callback_eval cap axis K w rest a ha tail
    rw [termStep_payload] at hv
    exact ⟨n,middle,hn,hm,(Option.some.inj hv).symm,hcallback⟩
  obtain ⟨t,next,ht,hfinal,hvalue,he⟩ :=
    IndexedRecordTraversal.loop_fold_peak_uniform_run ports TermMachine.command TermWords.payload cost
      (bounded cap axis K) totals update suffix (cap.length+(axis+1)+2*(K+1))
      (IndexedRecordTraversal.peakVisit TermWords.payload cost ws) contract
      (workspace_bits_le cap axis K) ws base h
      (IndexedRecordTraversal.visit_le_peakVisit TermWords.payload cost ws)
  refine ⟨t,next,ht,hfinal,?_,he⟩
  simpa [ownedScanFold,List.foldl_map,update] using hvalue


theorem loop_eval (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K ws base) (suffix : List Bool) :
    ∃ t next, t ≤ 1+budget cap axis K ws ∧ bounded cap axis K [] next ∧
      totals next = ownedScanFold (toNat cap) axis (ws.map TermWords.term) (totals base) ∧
      Eval (RecordPrograms.loop ports TermMachine.command) t
        (RecordPrograms.afterTag ports base (ws.map TermWords.payload) suffix)
        (RecordPrograms.state ports next false true false suffix []) := by

  obtain ⟨t,next,ht,hfinal,hvalue,he⟩ := loop_peak_eval cap axis K ws base h suffix
  exact ⟨t,next,ht,hfinal,hvalue,he.1⟩

/-- No callback premise remains: this is the actual finite polynomial
iterator with all record decoding and contribution calls charged. -/
/-- Persistent workspace, framed input and the maximum local term
allowance bound the full polynomial command, including setup. -/
def peakBudget (cap : List Bool) (axis K : Nat) (ws : List TermWords) (suffix : List Bool) : Nat :=
  cap.length+(axis+1)+2*(K+1)+(Encoding.encodeList id (ws.map TermWords.payload)).length+
    suffix.length+IndexedRecordTraversal.peakVisit TermWords.payload
      (fun w => TermMachine.cost cap axis w (K+1)) ws+2

theorem command_peak_eval (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K ws base) (suffix : List Bool)
    (v pr f : Bool) :
    ∃ t next, t ≤ 3+budget cap axis K ws ∧ bounded cap axis K [] next ∧
      totals next = ownedScanFold (toNat cap) axis (ws.map TermWords.term) (totals base) ∧
      ProducerControl.PeakEval (peakBudget cap axis K ws suffix) command t
        (RecordPrograms.state ports base v pr f (encodeRecords (ws.map TermWords.payload) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  obtain ⟨t,next,ht,hb,hval,hloop⟩ := loop_peak_eval cap axis K ws base h suffix
  let L := (Encoding.encodeList id (ws.map TermWords.payload)).length
  let C := IndexedRecordTraversal.peakVisit TermWords.payload (fun w => TermMachine.cost cap axis w (K+1)) ws
  let S := cap.length+(axis+1)+2*(K+1)+L+suffix.length+C
  have hw := workspace_bits_le cap axis K ws base h
  have hf := IndexedRecordTraversal.state_space_le ports (IndexedRecordTraversal.workspace ports base)
    v pr f (Encoding.encodeList id (ws.map TermWords.payload) ++ suffix) []
  rw [IndexedRecordTraversal.state_workspace] at hf
  simp only [List.length_append,List.length_nil,Nat.add_zero] at hf
  have hstart : stackBits (RecordPrograms.state ports base v pr f
      (Encoding.encodeList id (ws.map TermWords.payload) ++ suffix) []).stacks ≤ S := by
    dsimp [S,L]
    omega
  exact ⟨1+(1+t),next,by omega,hb,hval,
    IndexedRecordTraversal.setup_peak ports TermMachine.command (ws.map TermWords.payload)
      suffix base next v pr f S t hstart hloop⟩

theorem command_eval (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K ws base) (suffix : List Bool)
    (v pr f : Bool) :
    ∃ t next, t ≤ 3+budget cap axis K ws ∧ bounded cap axis K [] next ∧
      totals next = ownedScanFold (toNat cap) axis (ws.map TermWords.term) (totals base) ∧
      Eval command t
        (RecordPrograms.state ports base v pr f (encodeRecords (ws.map TermWords.payload) ++ suffix) [])
        (RecordPrograms.state ports next false true false suffix []) := by
  obtain ⟨t,next,ht,hb,hval,he⟩ := command_peak_eval cap axis K ws base h suffix v pr f
  exact ⟨t,next,ht,hb,hval,he.1⟩

def program := compiled command 0 7

/-- Actual fixed instruction trace, with total budget and all-prefix live
stack-bit bound. This conservative space bound charges the full trace budget. -/
theorem program_execution (cap : List Bool) (axis K : Nat) (ws : List TermWords)
    (base : Data) (h : bounded cap axis K ws base) (suffix : List Bool)
    (v pr f : Bool) :
    let start := RecordPrograms.state ports base v pr f (encodeRecords (ws.map TermWords.payload) ++ suffix) []
    ∃ t next, t ≤ 4+budget cap axis K ws ∧
      bounded cap axis K [] next ∧
      (totals next).value = (totals base).value +
        (((ws.map TermWords.term).filter fun w => GIR.Algebra.owner (toNat cap) w.1 == some axis).map Prod.snd).sum ∧
      Trace program t (start.withPC (some program.entry))
        ((RecordPrograms.state ports next false true false suffix []).withPC none) ∧
      ∀ k c, k ≤ t → Trace program k (start.withPC (some program.entry)) c →
        dataBits c ≤ dataBits (start.withPC (some program.entry : Option (Fin (StructuredCalls.size command+1)))) + 4+budget cap axis K ws := by
  dsimp only
  obtain ⟨t,next,ht,hb,hval,he⟩ := command_eval cap axis K ws base h suffix v pr f
  obtain ⟨htrace,hspace⟩ := ProducerControl.eval_halt_prefix_space he ht 0 7
  refine ⟨t+1,next,by omega,hb,?_,htrace,?_⟩
  · rw [hval,ownedScanFold_value]
  · intro k c hk hc
    have hs := hspace k c hk hc
    change dataBits c ≤ stackBits ((RecordPrograms.state ports base v pr f
      (encodeRecords (ws.map TermWords.payload) ++ suffix) []).stacks) + (3+budget cap axis K ws)+1 at hs
    change dataBits c ≤ stackBits ((RecordPrograms.state ports base v pr f
      (encodeRecords (ws.map TermWords.payload) ++ suffix) []).stacks) + 4+budget cap axis K ws
    omega

#print axioms accumulator_canonical
#print axioms contribution_canonical
#print axioms term_canonical
#print axioms bucket_width
#print axioms state_bounded
#print axioms term_mass_step
#print axioms callback_eval
#print axioms loop_eval
#print axioms command_eval
#print axioms program_execution
end GIR.Complexity.PolynomialMachine
