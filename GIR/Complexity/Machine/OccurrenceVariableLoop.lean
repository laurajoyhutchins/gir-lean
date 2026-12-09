import GIR.Complexity.Machine.OccurrenceVariablePrefix

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

theorem sequence_append_eval (xs ys : List Code) {t u : Nat} {d e f : Data}
    (h : Eval (sequence xs) t d e) (g : Eval (sequence ys) u e f) :
    Eval (sequence (xs++ys)) (t+u) d f := by
  induction xs generalizing t d e with
  | nil =>
    cases h with
    | base h =>
      cases h
      simpa only [List.nil_append,Nat.zero_add] using g
  | cons x xs ih =>
    cases h with
    | seq hfirst hrest =>
      simpa only [List.cons_append,sequence,Nat.add_assoc] using
        hfirst.seq (ih hrest g)

def variableCursor : Nat → List Bool
  | 0 => []
  | k+1 => Encoding.encodeNat k

theorem headerCursor (k : Nat) :
    Encoding.encodeNat k = decide (0 < k)::variableCursor k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Encoding.encodeNat,variableCursor,Nat.zero_lt_succ,decide_true,
      List.replicate_succ,List.cons_append]

def poppedVariableTag (d : Data) (k : Nat) : Data :=
  ⟨readRegs d.regs 8 9 (some (decide (0 < k))),
    Function.update d.stacks 11 (variableCursor k)⟩

theorem nextVariableTag_eval (d : Data) (k : Nat)
    (h : d.stacks 11 = Encoding.encodeNat k) :
    Eval nextVariableTag 1 d (poppedVariableTag d k) := by
  apply Eval.base
  have he := StructuredProgram.Eval.atom (.pop (11 : Fin 32) (8 : Fin 12) 9) d
  have hd : (StructuredProgram.Atom.pop (11 : Fin 32) (8 : Fin 12) 9).eval d =
      poppedVariableTag d k := by
    rw [headerCursor] at h
    simp [poppedVariableTag,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,StructuredProgram.State.withPC,execInstr,h]
  rw [← hd]
  exact he

set_option maxHeartbeats 5000000 in
/-- One ambient-variable visit consumes the next header tag, advances
the runtime query, emits exactly the selected group's cycle and
increments the marker iff that group is nonempty. All scratch ports
are restored, so the same measured command can be iterated. -/
theorem visitVariable_eval (d : Data) (words acc : List (List Bool)) (j k B : Nat)
    (hj : j ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hheader : d.stacks 11 = Encoding.encodeNat k)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hs : variableScratch d) :
    ∃ t e, t ≤ 1100*(B+1)*(words.length+1) ∧
      Eval visitVariable t d e ∧
      e.stacks 9 = Encoding.encodeList id
        ((cycleWords (groupWords (Encoding.encodeNat j) words 0)).reverse++acc) ∧
      e.stacks 22 = (if (groupWords (Encoding.encodeNat j) words 0).isEmpty
        then d.stacks 22 else true::d.stacks 22) ∧
      e.stacks 10 = Encoding.encodeList id words ∧
      e.stacks 12 = Encoding.encodeNat (j+1) ∧
      e.stacks 11 = variableCursor k ∧ e.regs 8 = decide (0 < k) ∧
      variableScratch e ∧
      (∀ p : Fin 32, p ≠ 9 → p ≠ 11 → p ≠ 12 → p ≠ 22 → e.stacks p = d.stacks p) := by
  let group := groupWords (Encoding.encodeNat j) words 0
  obtain ⟨hp,a,htp,hpRun,has,har⟩ := variablePrefix_eval d words j B hj hl hw horig hq hs
  obtain ⟨hgl,hgw⟩ := groupWords_sizes (Encoding.encodeNat j) words 0 B (by omega)
  have ha21 : a.stacks 21 = Encoding.encodeList id group++[] := by
    simp [has,group]
  have ha9 : a.stacks 9 = Encoding.encodeList id acc := by simp [has,hrows]
  have hsa : groupScratch a := by
    intro p h
    have hp21 : p ≠ 21 := by
      rcases h with h|h|h|h|h|h|h <;> subst p <;> decide
    rw [has,Function.update_of_ne hp21]
    exact variableScratch_group d hs p h
  obtain ⟨tg,b,htg,hgroup,hb9,hb21,hb22,hbf,hbr⟩ :=
    emitGroup_eval a group acc [] (2*B+1) hgw ha21 ha9 hsa
  have hb12 : b.stacks 12 = Encoding.encodeNat j :=
    (hbf 12 (by decide) (by decide) (by decide)).trans (by simp [has,hq])
  have hb11 : b.stacks 11 = Encoding.encodeNat k :=
    (hbf 11 (by decide) (by decide) (by decide)).trans (by simp [has,hheader])
  let c := pushed b 12 true
  have hc : Eval (mark 12) 2 b c := writeBit_eval b 12 true
  have hc11 : c.stacks 11 = Encoding.encodeNat k := by simp [c,pushed,hb11]
  let e := poppedVariableTag c k
  have he := nextVariableTag_eval c k hc11
  have htail := hgroup.seq (hc.seq (he.seq (.base (.skip _))))
  have hall : Eval visitVariable (hp+(tg+(2+(1+0)))) d e := by
    unfold visitVariable
    apply sequence_append_eval
      [copy 10 13 17,copy 12 17 29,move 17 15,seed 18,seed 19,groupProducer,
        clear 15,clear 18,seed 21,reverseRecordsAt groupReversePorts]
      [emitGroup,mark 12,nextVariableTag] hpRun htail
  refine ⟨_,e,?_,hall,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hcoef : 60*(2*(2*B+1)+4)+1 ≤ 361*(B+1) := by omega
    have hgl' : group.length ≤ words.length := hgl
    have hcost := Nat.mul_le_mul hcoef hgl'
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
    omega
  · simpa [e,poppedVariableTag,c,pushed,group] using hb9
  · have ha22 : a.stacks 22 = d.stacks 22 := by simp [has]
    simpa [e,poppedVariableTag,c,pushed,ha22,group] using hb22
  · have h := (hbf 10 (by decide) (by decide) (by decide)).trans
      (show a.stacks 10 = Encoding.encodeList id words by simp [has,horig])
    simpa [e,poppedVariableTag,c,pushed] using h
  · simp [e,poppedVariableTag,c,pushed,hb12,Encoding.encodeNat,List.replicate_succ]
  · simp [e,poppedVariableTag]
  · simp [e,poppedVariableTag,readRegs]
  · intro p h
    by_cases hp21 : p = 21
    · subst p; simpa [e,poppedVariableTag,c,pushed] using hb21
    have hp9 : p ≠ 9 := by intro he; subst p; simp at h
    have hp22 : p ≠ 22 := by intro he; subst p; simp at h
    have hp11 : p ≠ 11 := by intro he; subst p; simp at h
    have hp12 : p ≠ 12 := by intro he; subst p; simp at h
    have h' := (hbf p hp9 hp21 hp22).trans
      (show a.stacks p = d.stacks p by simp [has,hp21])
    simpa [e,poppedVariableTag,c,pushed,hp11,hp12,hs p h] using h'
  · intro p hp9 hp11 hp12 hp22
    by_cases hp21 : p = 21
    · subst p; simpa [e,poppedVariableTag,c,pushed,hs 21 (by decide)] using hb21
    have h' := (hbf p hp9 hp21 hp22).trans
      (show a.stacks p = d.stacks p by simp [has,hp21])
    simpa [e,poppedVariableTag,c,pushed,hp11,hp12] using h'

/-- Mathematical list of emitted cycles for successive ambient variables.
The input list is the actual source-order original-ID word. -/
def variableCycles (words : List (List Bool)) : Nat → Nat → List (List Bool)
  | _,0 => []
  | j,k+1 => cycleWords (groupWords (Encoding.encodeNat j) words 0) ++
      variableCycles words (j+1) k

def usedMarks (words : List (List Bool)) : Nat → Nat → List Bool
  | _,0 => []
  | j,k+1 =>
    (if (groupWords (Encoding.encodeNat j) words 0).isEmpty then [] else [true]) ++
      usedMarks words (j+1) k

set_option maxHeartbeats 5000000 in
/-- The complete actual ambient loop. It visits exactly k successive
variables, including variables with no copies. The same trace returns
the physical reverse row accumulator and the terminated unary used
marker word, with no extra group input. -/
theorem variableLoop_eval (d : Data) (words acc : List (List Bool)) (j k B : Nat)
    (hj : j+k ≤ B) (hl : words.length ≤ B)
    (hw : ∀ w ∈ words, w.length ≤ B+1)
    (horig : d.stacks 10 = Encoding.encodeList id words)
    (hq : d.stacks 12 = Encoding.encodeNat j)
    (hheader : d.stacks 11 = variableCursor k)
    (htag : d.regs 8 = decide (0 < k))
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hs : variableScratch d) :
    ∃ t e, t ≤ (1100*(B+1)*(words.length+1)+1)*k+1 ∧
      Eval (.while 8 visitVariable) t d e ∧
      e.stacks 9 = Encoding.encodeList id ((variableCycles words j k).reverse++acc) ∧
      e.stacks 22 = (usedMarks words j k).reverse++d.stacks 22 ∧
      e.stacks 10 = Encoding.encodeList id words ∧
      e.stacks 12 = Encoding.encodeNat (j+k) ∧
      e.stacks 11 = [] ∧ e.regs 8 = false ∧ variableScratch e ∧
      (∀ p : Fin 32, p ≠ 9 → p ≠ 11 → p ≠ 12 → p ≠ 22 → e.stacks p = d.stacks p) := by
  induction k generalizing d j acc with
  | zero =>
    have hf : d.regs 8 = false := htag
    refine ⟨1,d,by simp,Eval.while_false hf,?_,?_,horig,?_,hheader,hf,hs,?_⟩
    · simpa [variableCycles] using hrows
    · simp [usedMarks]
    · simpa using hq
    · intros; rfl
  | succ k ih =>
    let group := groupWords (Encoding.encodeNat j) words 0
    let acc' := (cycleWords group).reverse++acc
    have ht : d.regs 8 = true := by simpa using htag
    obtain ⟨t,a,hta,ha,ha9,ha22,ha10,ha12,ha11,ha8,has,haf⟩ :=
      visitVariable_eval d words acc j k B (by omega) hl hw horig hq hheader hrows hs
    obtain ⟨u,e,htu,he,he9,he22,he10,he12,he11,he8,hes,hef⟩ :=
      ih a acc' (j+1) (by omega) ha10 ha12 ha11 ha8 ha9 has
    refine ⟨t+u+1,e,?_,Eval.while_true ht ha he,?_,?_,he10,?_,he11,he8,hes,?_⟩
    · rw [Nat.mul_succ (1100*(B+1)*(words.length+1)+1) k]
      omega
    · simpa only [variableCycles,List.reverse_append,List.append_assoc,acc',group] using he9
    · rw [he22,ha22]
      by_cases h : group.isEmpty
      · simp [usedMarks,group,h]
      · simp [usedMarks,group,h,List.reverse_append,List.append_assoc]
    · rw [he12]
      congr 1
      omega
    · intro p h9 h11 h12 h22
      exact (hef p h9 h11 h12 h22).trans (haf p h9 h11 h12 h22)

#print axioms visitVariable_eval
#print axioms variableLoop_eval

end GIR.Complexity.OccurrenceReductionMachine
