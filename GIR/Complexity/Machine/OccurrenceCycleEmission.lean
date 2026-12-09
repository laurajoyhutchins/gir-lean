import GIR.Complexity.Machine.OccurrenceEdgeEmission

namespace GIR.Complexity.OccurrenceReductionMachine
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls StackRoutines
open SubexpNormalizeProgram (filterState reverseRecords_eval reverseRecords_budget)
open OccurrenceGroupProducer (groupWords scanCost)
open OccurrenceProducer (state10 rawRow originalWord numberedRows)

def cleared (d : Data) (port : Fin 32) : Data :=
  ⟨readRegs d.regs 0 1 none, clearStacks port d.stacks⟩

theorem clear_eval (d : Data) (port : Fin 32) :
    Eval (clear port) (2*(d.stacks port).length+3) d (cleared d port) :=
  .call _ (ListRegisterProgram.clear_run port 0 1 d.regs d.stacks)

set_option maxHeartbeats 2000000 in
/-- Read a group member in physical source order, without changing the
retained first/previous member or the accumulated rows. -/
theorem readGroupField_eval (d : Data) (dst : Fin 32)
    (hdst : dst = 24 ∨ dst = 26)
    (word tail : List Bool) (hsource : d.stacks 21 = Encoding.frame word++tail)
    (hscratch : d.stacks 23 = []) (hempty : d.stacks dst = []) :
    ∃ e : Data, Eval (readGroupField dst) (9*word.length+7) d e ∧
      e.stacks = Function.update (Function.update d.stacks 21 tail) dst word ∧
      (∀ j : Fin 12, 2 ≤ j.val → e.regs j = d.regs j) := by
  let reg := regs 2 (by decide)
  let ports := groupFieldPorts
  have hd21 : dst ≠ 21 := by rcases hdst with h|h <;> rw [h] <;> decide
  have hd23 : dst ≠ 23 := by rcases hdst with h|h <;> rw [h] <;> decide
  let a : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair (d.regs 0) (d.regs 1),
      ParserProgram.pair (Encoding.frame word++tail) []⟩
  let b : StructuredProgram.State 2 2 :=
    ⟨ParserProgram.pair false true, ParserProgram.pair tail word.reverse⟩
  have ha : projectState reg ports d = a := by
    apply congrArg₂ StructuredProgram.State.mk
    · funext j; fin_cases j <;> rfl
    · funext j; fin_cases j
      · exact hsource
      · exact hscratch
  have ht : Trace ParserProgram.frameProgram (6*word.length+4)
      ((projectState reg ports d).withPC (some ParserProgram.frameProgram.entry))
      (b.withPC none) := by
    rw [ha]
    have h := ParserProgram.frame_trace word tail [] (d.regs 0) (d.regs 1)
    rw [List.append_nil] at h
    exact h
  let c := embedState reg ports d b
  have hc := eval_call_from_state ParserProgram.frameProgram reg ports d
    reg.injective ports.injective ht
  have hcs : c.stacks = Function.update (Function.update d.stacks 21 tail) 23 word.reverse := by
    funext j
    by_cases h21 : j = 21
    · subst j
      simp only [Function.update_of_ne (by decide : (21 : Fin 32) ≠ 23), Function.update_self]
      exact embedState_stack reg ports d b ports.injective 0
    by_cases h23 : j = 23
    · subst j
      rw [Function.update_self]
      exact embedState_stack reg ports d b ports.injective 1
    rw [Function.update_of_ne h23,Function.update_of_ne h21]
    apply embedState_stack_frame
    rintro ⟨k,hk⟩
    fin_cases k
    · exact h21 hk.symm
    · exact h23 hk.symm
  let e : Data := ⟨readRegs c.regs 0 1 none, transferStacks 23 dst c.stacks⟩
  have hmove : Eval (move 23 dst) (3*(c.stacks 23).length+3) c e :=
    .call _ (ListRegisterProgram.transfer_run 23 dst 0 1 hd23.symm (by decide) c.regs c.stacks)
  have hlen : (c.stacks 23).length = word.length := by rw [hcs,Function.update_self,List.length_reverse]
  rw [hlen] at hmove
  have he := hc.seq (hmove.seq (.base (.skip _)))
  have htime : (6*word.length+4)+(3*word.length+3+0) = 9*word.length+7 := by omega
  rw [htime] at he
  refine ⟨e,he,?_,?_⟩
  · funext j
    change transferStacks 23 dst c.stacks j = _
    by_cases hd : j = dst
    · subst j
      rw [transferStacks_dst,hcs,Function.update_self,List.reverse_reverse,
        Function.update_self,Function.update_of_ne hd23,Function.update_of_ne hd21,hempty,List.append_nil]
    by_cases h23 : j = 23
    · subst j
      rw [transferStacks_src _ _ _ hd23.symm,Function.update_of_ne hd,
        Function.update_of_ne (by decide : (23 : Fin 32) ≠ 21),hscratch]
    rw [transferStacks_frame _ _ _ _ h23 hd,hcs,Function.update_of_ne h23,
      Function.update_of_ne hd]
  · intro j hj
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    have hj1 : j ≠ 1 := by intro h; subst j; omega
    change readRegs c.regs 0 1 none j = d.regs j
    rw [readRegs_frame _ _ _ _ _ hj0 hj1]
    apply embedState_register_frame
    rintro ⟨k,hk⟩
    have hval := congrArg Fin.val hk
    change k.val = j.val at hval
    have := k.isLt
    omega

def setReg (d : Data) (j : Fin 12) (b : Bool) : Data :=
  ⟨Function.update d.regs j b,d.stacks⟩

theorem setReg_eval (d : Data) (j : Fin 12) (b : Bool) :
    Eval (atom (.set j b)) 1 d (setReg d j b) :=
  .base (.atom _ _)

def poppedGroupTag (d : Data) (tag : Bool) (tail : List Bool) : Data :=
  ⟨readRegs d.regs 10 1 (some tag),Function.update d.stacks 21 tail⟩

theorem nextGroupTag_eval (d : Data) (tag : Bool) (tail : List Bool)
    (h : d.stacks 21 = tag::tail) :
    Eval nextGroupTag 1 d (poppedGroupTag d tag tail) := by
  apply Eval.base
  have he := StructuredProgram.Eval.atom (.pop (21 : Fin 32) (10 : Fin 12) 1) d
  have hd : (StructuredProgram.Atom.pop (21 : Fin 32) (10 : Fin 12) 1).eval d =
      poppedGroupTag d tag tail := by
    simp [poppedGroupTag,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,StructuredProgram.State.withPC,execInstr,h]
  rw [← hd]
  exact he

set_option maxHeartbeats 3000000 in
/-- One actual path iteration consumes a group record and the next list
tag, emits one exact implication, and advances the retained predecessor.
The marker and first occurrence are preserved. The loop flag records
whether a further member is present; the closing-edge flag is set. -/
theorem cycleBody_eval (d : Data) (word tail : List Bool) (tag : Bool)
    (hsource : d.stacks 21 = Encoding.frame word++tag::tail)
    (h23 : d.stacks 23 = []) (h26 : d.stacks 26 = [])
    (h27 : d.stacks 27 = []) (h28 : d.stacks 28 = []) (h29 : d.stacks 29 = []) :
    ∃ t e, t ≤ 60*((d.stacks 25).length+word.length+4) ∧
      Eval cycleBody t d e ∧
      e.stacks = Function.update
        (Function.update
          (Function.update d.stacks 9
            (true::(Encoding.frame (edgeWord (d.stacks 25) word)++d.stacks 9)))
          25 word) 21 tail ∧
      e.regs 10 = tag ∧ e.regs 11 = true ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  obtain ⟨a,ha,has,har⟩ := readGroupField_eval d 26 (Or.inr rfl) word (tag::tail)
    hsource h23 h26
  have ha25 : a.stacks 25 = d.stacks 25 := by simp [has]
  have ha26 : a.stacks 26 = word := by simp [has]
  obtain ⟨t,b,ht,hb,hbs,hbr⟩ := emitEdge_eval a 26 (Or.inr rfl)
    (by simp [has,h27]) (by simp [has,h28]) (by simp [has,h29])
  let c := cleared b 25
  have hc := clear_eval b 25
  let u := copied c 26 25
  have hu := copy_eval c 26 25 29 (by decide) (by decide) (by decide)
    (by simp [c,cleared,clearStacks,hbs,has,h29])
  let v := cleared u 26
  have hv := clear_eval u 26
  let w := setReg v 11 true
  have hw := setReg_eval v 11 true
  have hnext : w.stacks 21 = tag::tail := by
    simp [w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has]
  let e := poppedGroupTag w tag tail
  have he := nextGroupTag_eval w tag tail hnext
  have h25 : b.stacks 25 = d.stacks 25 := by simp [hbs,ha25]
  have h26c : c.stacks 26 = word := by simp [c,cleared,clearStacks,hbs,ha26]
  have h26u : u.stacks 26 = word := by simp [u,copied,copyStacks,h26c]
  have hall := ha.seq (hb.seq (hc.seq (hu.seq (hv.seq (hw.seq (he.seq (.base (.skip _))))))))
  refine ⟨9*word.length+7+(t+(2*(b.stacks 25).length+3+
    (7*(c.stacks 26).length+5+(2*(u.stacks 26).length+3+(1+(1+0)))))),
    e,?_,?_,?_,?_,?_,?_⟩
  · rw [h25,h26c,h26u] 
    rw [ha25,ha26] at ht
    omega
  · exact hall
  · funext j
    by_cases h9 : j = 9
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has,ha25,ha26]
    by_cases h25j : j = 25
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has]
    by_cases h21 : j = 21
    · subst j
      simp [e,poppedGroupTag]
    by_cases h26j : j = 26
    · subst j
      simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,h26]
    simp [e,poppedGroupTag,w,setReg,v,cleared,clearStacks,u,copied,copyStacks,c,hbs,has,
      h9,h25j,h21,h26j]
  · simp [e,poppedGroupTag,readRegs]
  · simp [e,poppedGroupTag,w,setReg,readRegs]
  · intro j hj hj10 hj11
    have hj0 : j ≠ 0 := by intro h; subst j; omega
    have hj1 : j ≠ 1 := by intro h; subst j; omega
    simp only [e,poppedGroupTag,w,setReg,v,cleared,u,copied,c]
    rw [readRegs_frame _ _ _ _ _ hj10 hj1,Function.update_of_ne hj11,
      readRegs_frame _ _ _ _ _ hj0 hj1,readRegs_frame _ _ _ _ _ hj0 hj1,
      readRegs_frame _ _ _ _ _ hj0 hj1,hbr j hj,har j (by omega)]

#print axioms cycleBody_eval


/-- Path edges in their actual visitation order, excluding the closing
edge. The last retained word is defined by the same successive path. -/
def pathEdges (first : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | w::ws => edgeWord first w :: pathEdges w ws

def pathEnd (first : List Bool) : List (List Bool) → List Bool
  | [] => first
  | w::ws => pathEnd w ws

def pathCursor (words : List (List Bool)) (suffix : List Bool) : List Bool :=
  match words with
  | [] => suffix
  | w::ws => Encoding.frame w++Encoding.encodeList id ws++suffix

set_option maxHeartbeats 3000000 in
/-- The actual group path loop produces every consecutive edge, in
reverse accumulator order. It preserves the retained first member
and marker stack. The bound is linear in the number of edges and
the maximum encoded member width. -/
theorem cycleLoop_eval (d : Data) (words acc : List (List Bool))
    (suffix : List Bool) (B : Nat)
    (hprev : (d.stacks 25).length ≤ B)
    (hwords : ∀ w ∈ words, w.length ≤ B)
    (hsource : d.stacks 21 = pathCursor words suffix)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (htag : d.regs 10 = !words.isEmpty)
    (hscratch : ∀ j : Fin 32, j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 →
      d.stacks j = []) :
    ∃ t e, t ≤ (60*(2*B+4)+1)*words.length+1 ∧
      Eval (.while 10 cycleBody) t d e ∧
      e.stacks 9 = Encoding.encodeList id ((pathEdges (d.stacks 25) words).reverse++acc) ∧
      e.stacks 25 = pathEnd (d.stacks 25) words ∧ e.stacks 21 = suffix ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 25 → j ≠ 21 → e.stacks j = d.stacks j) ∧
      e.regs 10 = false ∧ e.regs 11 = (d.regs 11 || !words.isEmpty) ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  induction words generalizing d acc with
  | nil =>
    have hf : d.regs 10 = false := htag
    refine ⟨1,d,by simp,Eval.while_false hf,?_,rfl,hsource,?_,hf,?_,?_⟩
    · simpa [pathEdges] using hrows
    · intros; rfl
    · simp
    · intros; rfl
  | cons w ws ih =>
    let tail := pathCursor ws suffix
    let tag := !ws.isEmpty
    have hword := hwords w (by simp)
    have hs : d.stacks 21 = Encoding.frame w++tag::tail := by
      rw [hsource]
      cases ws <;> simp [pathCursor,tail,tag,Encoding.encodeList,List.append_assoc]
    obtain ⟨t,a,ht,he,has,ha10,ha11,har⟩ :=
      cycleBody_eval d w tail tag hs
        (hscratch 23 (by simp)) (hscratch 26 (by simp))
        (hscratch 27 (by simp)) (hscratch 28 (by simp)) (hscratch 29 (by simp))
    have ha25 : a.stacks 25 = w := by simp [has]
    have ha21 : a.stacks 21 = tail := by simp [has]
    have ha9 : a.stacks 9 = Encoding.encodeList id (edgeWord (d.stacks 25) w::acc) := by
      simp [has,hrows,Encoding.encodeList]
    have haf (j : Fin 32) (h9 : j ≠ 9) (h25 : j ≠ 25) (h21 : j ≠ 21) :
        a.stacks j = d.stacks j := by simp [has,h9,h25,h21]
    have hascratch (j : Fin 32)
        (hj : j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29) : a.stacks j = [] := by
      rcases hj with h|h|h|h|h <;> subst j <;> simp [has] <;> apply hscratch <;> simp
    obtain ⟨u,e,hu,hl,he9,he25,he21,hef,he10,he11,her⟩ :=
      ih a (edgeWord (d.stacks 25) w::acc) (by rw [ha25]; exact hword)
        (fun x hx => hwords x (by simp [hx])) ha21 ha9 ha10 hascratch
    have htrue : d.regs 10 = true := htag
    refine ⟨t+u+1,e,?_,Eval.while_true htrue he hl,?_,?_,he21,?_,he10,?_,?_⟩
    · have hstep : t ≤ 60*(2*B+4) := by omega
      have hmul : (60*(2*B+4)+1)*(w::ws).length =
          (60*(2*B+4)+1)*ws.length+(60*(2*B+4)+1) := by
        simp only [List.length_cons]
        ring
      rw [hmul]
      omega
    · rw [ha25] at he9
      simpa only [pathEdges,List.reverse_cons,List.append_assoc,List.singleton_append] using he9
    · simpa only [pathEnd,ha25] using he25
    · intro j h9 h25 h21
      exact (hef j h9 h25 h21).trans (haf j h9 h25 h21)
    · simp [he11,ha11]
    · intro j hj h10 h11
      exact (her j hj h10 h11).trans (har j hj h10 h11)

#print axioms cycleLoop_eval


/-- Cycle records in forward emission order; empty and singleton groups
have no edges. -/
def cycleWords : List (List Bool) → List (List Bool)
  | [] | [_] => []
  | a::b::ws => pathEdges a (b::ws) ++ [edgeWord (pathEnd a (b::ws)) a]

theorem pathEnd_mem (a : List Bool) (ws : List (List Bool)) :
    pathEnd a ws ∈ a::ws := by
  induction ws generalizing a with
  | nil => simp [pathEnd]
  | cons w ws ih =>
    exact List.mem_cons_of_mem _ (ih w)

def groupScratch (d : Data) : Prop :=
  ∀ j : Fin 32, j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
    j = 27 ∨ j = 28 ∨ j = 29 → d.stacks j = []

theorem groupScratch_get (d : Data) (h : groupScratch d)
    (j : Fin 32) (hj : j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨
      j = 27 ∨ j = 28 ∨ j = 29) : d.stacks j = [] := h j hj

theorem clearPair_eval (d : Data) :
    Eval (sequence [clear 24,clear 25])
      (2*(d.stacks 24).length+3+(2*(d.stacks 25).length+3))
      d (cleared (cleared d 24) 25) := by
  have h := clear_eval (cleared d 24) 25
  have hlen : ((cleared d 24).stacks 25).length = (d.stacks 25).length := by
    simp [cleared,clearStacks]
  rw [hlen] at h
  simpa only [sequence,Nat.add_zero] using
    (clear_eval d 24).seq (h.seq (.base (.skip _)))

theorem popGroupList_eval (d : Data) (words : List (List Bool)) (suffix : List Bool)
    (h : d.stacks 21 = Encoding.encodeList id words++suffix) :
    Eval nextGroupTag 1 d (poppedGroupTag d (!words.isEmpty) (pathCursor words suffix)) := by
  apply nextGroupTag_eval
  rw [h]
  cases words <;> rfl

theorem closeGroup_eval (d : Data) (first prev : List Bool)
    (ws : List (List Bool)) (acc : List (List Bool)) (B : Nat)
    (hf : d.stacks 24 = first) (hp : d.stacks 25 = prev)
    (hfirst : first.length ≤ B) (hprev : prev.length ≤ B)
    (hr : d.stacks 9 = Encoding.encodeList id acc)
    (hflag : d.regs 11 = !ws.isEmpty)
    (h27 : d.stacks 27 = []) (h28 : d.stacks 28 = []) (h29 : d.stacks 29 = []) :
    ∃ t e, t ≤ 80*B+161 ∧
      Eval (.ite 11 (emitEdge 25 24) (.base .skip)) t d e ∧
      e.stacks 9 = Encoding.encodeList id
        ((if ws.isEmpty then [] else [edgeWord prev first])++acc) ∧
      (∀ j : Fin 32, j ≠ 9 → e.stacks j = d.stacks j) ∧
      (∀ j : Fin 12, 3 ≤ j.val → e.regs j = d.regs j) := by
  cases ws with
  | nil =>
    have hz : d.regs 11 = false := hflag
    refine ⟨1,d,by omega,Eval.ite_false hz (.base (.skip _)),?_,?_,?_⟩
    · simpa using hr
    · intros; rfl
    · intros; rfl
  | cons w ws =>
    have ht : d.regs 11 = true := hflag
    obtain ⟨t,e,htime,he,hes,her⟩ := emitEdge_eval d 24 (Or.inl rfl) h27 h28 h29
    refine ⟨t+1,e,?_,Eval.ite_true ht he,?_,?_,her⟩
    · rw [hf,hp] at htime; omega
    · simp [hes,hf,hp,hr,Encoding.encodeList]
    · intro j hj
      simp [hes,hj]

set_option maxHeartbeats 5000000 in
/-- Complete measured group service: zero edges for zero or one copy,
the exact directed cycle otherwise, and one used-variable marker iff
nonempty. Every scratch port is returned to its original empty state.
The ambient-loop registers (8 and 9) are preserved. -/
theorem emitGroup_eval (d : Data) (words acc : List (List Bool))
    (suffix : List Bool) (B : Nat)
    (hwords : ∀ w ∈ words, w.length ≤ B)
    (hsource : d.stacks 21 = Encoding.encodeList id words++suffix)
    (hrows : d.stacks 9 = Encoding.encodeList id acc)
    (hscratch : groupScratch d) :
    ∃ t e, t ≤ (60*(2*B+4)+1)*words.length+200*(B+1) ∧
      Eval emitGroup t d e ∧
      e.stacks 9 = Encoding.encodeList id ((cycleWords words).reverse++acc) ∧
      e.stacks 21 = suffix ∧
      e.stacks 22 = (if words.isEmpty then d.stacks 22 else true::d.stacks 22) ∧
      (∀ j : Fin 32, j ≠ 9 → j ≠ 21 → j ≠ 22 → e.stacks j = d.stacks j) ∧
      (∀ j : Fin 12, 3 ≤ j.val → j ≠ 10 → j ≠ 11 → e.regs j = d.regs j) := by
  let a := setReg d 11 false
  have ha := setReg_eval d 11 false
  have ha21 : a.stacks 21 = Encoding.encodeList id words++suffix := hsource
  let b := poppedGroupTag a (!words.isEmpty) (pathCursor words suffix)
  have hb := popGroupList_eval a words suffix ha21
  have hb10 : b.regs 10 = !words.isEmpty := by simp [b,poppedGroupTag,readRegs]
  have hb11 : b.regs 11 = false := by simp [b,poppedGroupTag,a,setReg,readRegs]
  have hbf (j : Fin 32) (hj : j ≠ 21) : b.stacks j = d.stacks j := by
    simp [b,poppedGroupTag,a,setReg,hj]
  have hbr (j : Fin 12) (hj : 3 ≤ j.val) (h10 : j ≠ 10) (h11 : j ≠ 11) :
      b.regs j = d.regs j := by
    have h1 : j ≠ 1 := by intro h; subst j; omega
    simp [b,poppedGroupTag,a,setReg,readRegs,h10,h11,h1]
  cases words with
  | nil =>
    have hz : b.regs 10 = false := hb10
    have hc := Eval.ite_false (test := (10 : Fin 12))
      (yes := sequence [mark 22, readGroupField 24, copy 24 25 29,
        nextGroupTag, .while 10 cycleBody,
        .ite 11 (emitEdge 25 24) (.base .skip), clear 24, clear 25]) hz
      (Eval.base (StructuredProgram.Eval.skip b))
    refine ⟨3,b,by simp; omega,?_,?_,?_,?_,?_,hbr⟩
    · exact ha.seq (hb.seq (hc.seq (.base (.skip _))))
    · simpa [cycleWords] using (hbf 9 (by decide)).trans hrows
    · simp [b,poppedGroupTag,pathCursor]
    · simpa using hbf 22 (by decide)
    · intro j _ h21 _
      exact hbf j h21
  | cons first ws =>
    have hf := hwords first (by simp)
    have ht : b.regs 10 = true := hb10
    let c := pushed b 22 true
    have hc : Eval (mark 22) 2 b c := writeBit_eval b 22 true
    have hc21 : c.stacks 21 = Encoding.frame first++(Encoding.encodeList id ws++suffix) := by
      simp [c,pushed,b,poppedGroupTag,pathCursor,List.append_assoc]
    have hcf (j : Fin 32) (h21 : j ≠ 21) (h22 : j ≠ 22) :
        c.stacks j = d.stacks j := by simp [c,pushed,h22,hbf j h21]
    obtain ⟨u,hu,hus,hur⟩ := readGroupField_eval c 24 (Or.inl rfl) first
      (Encoding.encodeList id ws++suffix) hc21
      (by rw [hcf 23 (by decide) (by decide)]; exact hscratch 23 (by simp))
      (by rw [hcf 24 (by decide) (by decide)]; exact hscratch 24 (by simp))
    let v := copied u 24 25
    have hv := copy_eval u 24 25 29 (by decide) (by decide) (by decide)
      (by rw [hus]; simp; rw [hcf 29 (by decide) (by decide)]; exact hscratch 29 (by simp))
    have hu24 : u.stacks 24 = first := by simp [hus]
    have hv24 : v.stacks 24 = first := by simp [v,copied,copyStacks,hu24]
    have hv25 : v.stacks 25 = first := by
      simp [v,copied,copyStacks,hu24,hus,hcf 25 (by decide) (by decide),hscratch 25 (by simp)]
    have hv21 : v.stacks 21 = Encoding.encodeList id ws++suffix := by
      simp [v,copied,copyStacks,hus]
    let w := poppedGroupTag v (!ws.isEmpty) (pathCursor ws suffix)
    have hw := popGroupList_eval v ws suffix hv21
    have hwf (j : Fin 32) (h21 : j ≠ 21) (h22 : j ≠ 22)
        (h24 : j ≠ 24) (h25 : j ≠ 25) : w.stacks j = d.stacks j := by
      simp [w,poppedGroupTag,v,copied,copyStacks,hus,h21,h24,h25,hcf j h21 h22]
    have hw25 : w.stacks 25 = first := by simp [w,poppedGroupTag,hv25]
    have hw24 : w.stacks 24 = first := by simp [w,poppedGroupTag,hv24]
    have hw22 : w.stacks 22 = true::d.stacks 22 := by
      simp [w,poppedGroupTag,v,copied,copyStacks,hus,c,pushed,hbf 22 (by decide)]
    have hw11 : w.regs 11 = false := by
      simp [w,poppedGroupTag,v,copied,readRegs,hur 11 (by decide),c,pushed,hb11]
    have hw10 : w.regs 10 = !ws.isEmpty := by simp [w,poppedGroupTag,readRegs]
    have hwr (j : Fin 12) (hj : 3 ≤ j.val) (h10 : j ≠ 10) (h11 : j ≠ 11) :
        w.regs j = d.regs j := by
      have h0 : j ≠ 0 := by intro h; subst j; omega
      have h1 : j ≠ 1 := by intro h; subst j; omega
      simp [w,poppedGroupTag,v,copied,readRegs,h10,h1,h0,hur j (by omega),c,pushed,
        hbr j hj h10 h11]
    have hwscratch : ∀ j : Fin 32, j = 23 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 →
        w.stacks j = [] := by
      intro j hj
      rcases hj with h|h|h|h|h <;> subst j <;>
        rw [hwf _ (by decide) (by decide) (by decide) (by decide)] <;>
        apply hscratch <;> simp
    obtain ⟨t,x,htime,hloop,hx9,hx25,hx21,hxf,hx10,hx11,hxr⟩ :=
      cycleLoop_eval w ws acc suffix B (by rw [hw25]; exact hf)
        (fun l hl => hwords l (by simp [hl])) (by simp [w,poppedGroupTag])
        ((hwf 9 (by decide) (by decide) (by decide) (by decide)).trans hrows)
        hw10 hwscratch
    rw [hw25] at hx9 hx25
    have hx24 : x.stacks 24 = first := (hxf 24 (by decide) (by decide) (by decide)).trans hw24
    have hxprev : (pathEnd first ws).length ≤ B := hwords _ (pathEnd_mem first ws)
    have hxflag : x.regs 11 = !ws.isEmpty := by rw [hx11,hw11]; simp
    obtain ⟨tc,y,htc,hclose,hy9,hyf,hyr⟩ := closeGroup_eval x first (pathEnd first ws) ws
      ((pathEdges first ws).reverse++acc) B hx24 hx25 hf hxprev hx9 hxflag
      ((hxf 27 (by decide) (by decide) (by decide)).trans (hwscratch 27 (by simp)))
      ((hxf 28 (by decide) (by decide) (by decide)).trans (hwscratch 28 (by simp)))
      ((hxf 29 (by decide) (by decide) (by decide)).trans (hwscratch 29 (by simp)))
    have hy24 : y.stacks 24 = first := (hyf 24 (by decide)).trans hx24
    have hy25 : y.stacks 25 = pathEnd first ws := (hyf 25 (by decide)).trans hx25
    let e := cleared (cleared y 24) 25
    have hclear := clearPair_eval y
    have hbranch := hc.seq (hu.seq (hv.seq (hw.seq (hloop.seq
      (hclose.seq ((clear_eval y 24).seq
        ((clear_eval (cleared y 24) 25).seq (.base (.skip _)))))))))
    have hwhole := ha.seq (hb.seq ((Eval.ite_true (test := (10 : Fin 12)) (no := .base .skip) ht hbranch).seq
      (.base (.skip _))))
    refine ⟨_,e,?_,hwhole,?_,?_,?_,?_,?_⟩
    · have hlen : ((cleared y 24).stacks 25).length = (pathEnd first ws).length := by
        simp [cleared,clearStacks,hy25]
      rw [hu24,hy24,hlen]
      have hmul : (60*(2*B+4)+1)*(first::ws).length =
          (60*(2*B+4)+1)*ws.length+(60*(2*B+4)+1) := by
        simp only [List.length_cons]
        ring
      rw [hmul]
      omega
    · have hcword : (cycleWords (first::ws)).reverse++acc =
          (if ws.isEmpty then [] else [edgeWord (pathEnd first ws) first])++
            ((pathEdges first ws).reverse++acc) := by
        cases ws <;> simp [cycleWords,pathEdges,List.reverse_append,List.append_assoc]
      simpa [e,cleared,clearStacks,hcword] using hy9
    · simpa [e,cleared,clearStacks,hyf 21 (by decide)] using hx21
    · have h := (hyf 22 (by decide)).trans
        ((hxf 22 (by decide) (by decide) (by decide)).trans hw22)
      simpa [e,cleared,clearStacks] using h
    · intro j h9 h21 h22
      by_cases h24 : j = 24
      · subst j; simp [e,cleared,clearStacks,hscratch 24 (by simp)]
      by_cases h25 : j = 25
      · subst j; simp [e,cleared,clearStacks,hscratch 25 (by simp)]
      have h := (hyf j h9).trans ((hxf j h9 h25 h21).trans (hwf j h21 h22 h24 h25))
      simpa [e,cleared,clearStacks,h24,h25] using h
    · intro j hj h10 h11
      have h0 : j ≠ 0 := by intro h; subst j; omega
      have h1 : j ≠ 1 := by intro h; subst j; omega
      simp [e,cleared,readRegs,h0,h1,hyr j hj,hxr j hj h10 h11,hwr j hj h10 h11]

#print axioms emitGroup_eval

end GIR.Complexity.OccurrenceReductionMachine
