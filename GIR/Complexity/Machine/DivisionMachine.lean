import GIR.Complexity.Machine.UnaryDoubleMachine
namespace GIR.Complexity.DivisionMachine
open OAI.Algorithms.SubexponentialSAT.StructuredProgram
open OAI.Algorithms.SubexponentialSAT.BitProgram
open GIR.Complexity.UnaryCancelMachine (data)

abbrev Data := State 4 5
abbrev Code := Cmd 4 5

def widenStack (i : Fin 3) : Fin 5 := ⟨i.val,by omega⟩
def widenAtom : Atom 4 3 → Atom 4 5
  | .set a b => .set a b
  | .copy a b => .copy a b
  | .bnot a b => .bnot a b
  | .band a b c => .band a b c
  | .bor a b c => .bor a b c
  | .bxor a b c => .bxor a b c
  | .push i a => .push (widenStack i) a
  | .peek i a b => .peek (widenStack i) a b
  | .pop i a b => .pop (widenStack i) a b

def widen : Cmd 4 3 → Code
  | .skip => .skip
  | .atom a => .atom (widenAtom a)
  | .seq a b => .seq (widen a) (widen b)
  | .ite r a b => .ite r (widen a) (widen b)
  | .while r a => .while r (widen a)

def frame (d : State 4 3) (input output : List Bool) : Data :=
  ⟨d.regs,fun i => if h : i.val < 3 then d.stacks ⟨i.val,h⟩
    else if i = 3 then input else output⟩

@[simp] theorem frame_stack (d : State 4 3) (input output : List Bool) (i : Fin 3) :
    (frame d input output).stacks (widenStack i) = d.stacks i := by
  simp [frame,widenStack,i.isLt]

private theorem frame_update (s : Fin 3 → List Bool) (i : Fin 3) (v input output : List Bool) (regs : Fin 4 → Bool) :
    Function.update (frame ⟨regs,s⟩ input output).stacks (widenStack i) v =
      (frame ⟨regs,Function.update s i v⟩ input output).stacks := by
  funext j
  by_cases h : j.val < 3
  · have he : (j = widenStack i) ↔ (⟨j.val,h⟩ : Fin 3) = i := by
      simp [Fin.ext_iff,widenStack]
    by_cases hj : j = widenStack i
    · subst j; simp [Function.update,frame,widenStack,i.isLt]
    · have hh := mt he.mpr hj
      simp [Function.update,frame,h,hh,hj]
  · have hn : j ≠ widenStack i := by intro he; subst j; exact h i.isLt
    simp [Function.update,frame,h,hn]

private theorem widenAtom_eval (a : Atom 4 3) (d : State 4 3) (input output : List Bool) :
    (widenAtom a).eval (frame d input output) = frame (a.eval d) input output := by
  cases d with
  | mk regs stks =>
    cases a <;> simp [widenAtom,Atom.eval,Atom.instr,State.ofCfg,execInstr,frame_stack,frame_update] <;> rfl

theorem widen_eval {c : Cmd 4 3} {t : Nat} {a b : State 4 3}
    (h : Eval c t a b) (input output : List Bool) :
    Eval (widen c) t (frame a input output) (frame b input output) := by
  induction h with
  | skip d => exact .skip _
  | atom a d => rw [← widenAtom_eval a d input output]; exact .atom _ _
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true ht _ ih => exact .ite_true ht ih
  | ite_false ht _ ih => exact .ite_false ht ih
  | while_false ht => exact .while_false ht
  | while_true ht _ _ ih ih' => exact .while_true ht ih ih'


def scan (den : List Unit) : List Bool → List Unit → List Bool → List Bool × List Unit
  | [], r, q => (q,r)
  | b::bs, r, q =>
    let v := SmallDivisor.twicePlus b r
    match SmallDivisor.cancel v den with
    | none => scan den bs v (false::q)
    | some rem => scan den bs rem (true::q)

def ready (regs : Fin 4 → Bool) (r y : Nat) (input output : List Bool) : Data :=
  frame (data (readRegs regs 0 1 input.head?) r y 0) input output

def body : Code := .seq (.seq (.atom (.pop 3 3 1))
  (.seq (widen UnaryDoubleMachine.digitCommand) (.atom (.push 4 3))))
  (.atom (.peek 3 0 1))

def command : Code := .seq (.atom (.peek 3 0 1)) (.while 1 body)

private theorem eq_state (a b : Data) (hr : ∀ i, a.regs i = b.regs i)
    (hs : ∀ i, a.stacks i = b.stacks i) : a = b := by
  cases a; cases b; simp only [State.mk.injEq]; exact ⟨funext hr,funext hs⟩

private theorem stack_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

private theorem peek_eval (regs : Fin 4 → Bool) (r y : Nat) (input output : List Bool) :
    Eval (.atom (.peek 3 0 1)) 1 (frame (data regs r y 0) input output)
      (ready regs r y input output) := by
  have he : (Atom.peek 3 0 1 : Atom 4 5).eval (frame (data regs r y 0) input output) =
      ready regs r y input output := rfl
  rw [← he]; exact .atom _ _

private theorem pop_eval (regs : Fin 4 → Bool) (r y : Nat) (b : Bool) (bs output : List Bool) :
    let rs := readRegs (readRegs regs 0 1 (some b)) 3 1 (some b)
    Eval (.atom (.pop 3 3 1)) 1 (ready regs r y (b::bs) output)
      (frame (data rs r y 0) bs output) := by
  dsimp only
  have he : (Atom.pop 3 3 1 : Atom 4 5).eval (ready regs r y (b::bs) output) =
      frame (data (readRegs (readRegs regs 0 1 (some b)) 3 1 (some b)) r y 0) bs output := by
    apply eq_state
    · intro i; rfl
    · intro i; rcases stack_cases i with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [← he]; exact .atom _ _

private theorem push_eval (d : State 4 3) (input output : List Bool) :
    Eval (.atom (.push 4 3)) 1 (frame d input output) (frame d input (d.regs 3::output)) := by
  have he : (Atom.push 4 3 : Atom 4 5).eval (frame d input output) = frame d input (d.regs 3::output) := by
    apply eq_state
    · intro i; rfl
    · intro i; rcases stack_cases i with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [← he]; exact .atom _ _

private theorem local_data (d : State 4 3) (r y : Nat)
    (h0 : d.stacks 0 = List.replicate r true) (h1 : d.stacks 1 = List.replicate y true)
    (h2 : d.stacks 2 = []) : d = data d.regs r y 0 := by
  cases d with
  | mk regs stks =>
    congr 1
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> assumption

private theorem body_eval (regs : Fin 4 → Bool) (r den : List Unit) (b : Bool) (bs q : List Bool)
    (hr : r.length < den.length) :
    let v := SmallDivisor.twicePlus b r
    let next := match SmallDivisor.cancel v den with
      | none => (false,v)
      | some rem => (true,rem)
    ∃ t regs', t ≤ 19*den.length+16 ∧ next.2.length < den.length ∧
      Eval body t (ready regs r.length den.length (b::bs) q)
        (ready regs' next.2.length den.length bs (next.1::q)) := by
  dsimp only
  let rs := readRegs (readRegs regs 0 1 (some b)) 3 1 (some b)
  have hb : rs 3 = b := by rfl
  obtain ⟨t,out,ht,he,hden,hscratch,hresult⟩ := UnaryDoubleMachine.digitCommand_refines rs r den hr
  rw [hb] at hresult
  have hp := pop_eval regs r.length den.length b bs q
  have hw := widen_eval he bs q
  have hq := push_eval out bs q
  cases hc : SmallDivisor.cancel (SmallDivisor.twicePlus b r) den with
  | none =>
    rw [hc] at hresult
    obtain ⟨hbit,hrem,hbound⟩ := hresult
    have hd := local_data out _ _ hrem hden hscratch
    have hf := peek_eval out.regs (SmallDivisor.twicePlus b r).length den.length bs (false::q)
    have hh := Eval.seq hp (Eval.seq hw hq)
    rw [hbit,hd] at hh
    exact ⟨_,out.regs,by omega,hbound,Eval.seq hh hf⟩
  | some rem =>
    rw [hc] at hresult
    obtain ⟨hbit,hrem,hbound⟩ := hresult
    have hd := local_data out _ _ hrem hden hscratch
    have hf := peek_eval out.regs rem.length den.length bs (true::q)
    have hh := Eval.seq hp (Eval.seq hw hq)
    rw [hbit,hd] at hh
    exact ⟨_,out.regs,by omega,hbound,Eval.seq hh hf⟩

/-- One fixed while program consumes the MSB-first input and pushes each
quotient bit onto the LSB-first output stack. -/
theorem loop_eval (regs : Fin 4 → Bool) (den : List Unit) (input : List Bool)
    (r : List Unit) (q : List Bool) (hr : r.length < den.length) :
    let out := scan den input r q
    ∃ t regs', t ≤ input.length*(19*den.length+17)+1 ∧ out.2.length < den.length ∧
      Eval (.while 1 body) t (ready regs r.length den.length input q)
        (ready regs' out.2.length den.length [] out.1) := by
  induction input generalizing regs r q with
  | nil =>
    exact ⟨1,regs,by simp,hr,.while_false (by rfl)⟩
  | cons b bs ih =>
    obtain ⟨t,regs',ht,hbound,he⟩ := body_eval regs r den b bs q hr
    let v := SmallDivisor.twicePlus b r
    cases hc : SmallDivisor.cancel v den with
    | none =>
      change SmallDivisor.cancel (SmallDivisor.twicePlus b r) den = none at hc
      rw [hc] at hbound he
      obtain ⟨u,rs,hu,hb,hloop⟩ := ih regs' (SmallDivisor.twicePlus b r) (false::q) hbound
      refine ⟨t+u+1,rs,?_,?_,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
      · simpa [scan,hc] using hb
      · simpa [scan,hc] using (Eval.while_true (by rfl) he hloop)
    | some rem =>
      change SmallDivisor.cancel (SmallDivisor.twicePlus b r) den = some rem at hc
      rw [hc] at hbound he
      obtain ⟨u,rs,hu,hb,hloop⟩ := ih regs' rem (true::q) hbound
      refine ⟨t+u+1,rs,?_,?_,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
      · simpa [scan,hc] using hb
      · simpa [scan,hc] using (Eval.while_true (by rfl) he hloop)

private theorem scan_append (den : List Unit) (xs ys : List Bool) (r : List Unit) (q : List Bool) :
    scan den (xs++ys) r q = scan den ys (scan den xs r q).2 (scan den xs r q).1 := by
  induction xs generalizing r q with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append,scan]
    split <;> exact ih _ _

theorem scan_reverse (den : List Unit) (xs : List Bool) :
    scan den xs.reverse [] [] = SmallDivisor.divideWord den xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,scan_append,ih]
    simp only [scan,SmallDivisor.divideWord]
    split <;> simp_all

/-- Full preloaded division, preserving the divisor and clearing scratch.
The input word is reversed before loading; construction of that input is
not charged here. The output is in the original little-endian convention. -/
theorem command_eval (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool) (hd : 0 < den.length) :
    ∃ t regs', t ≤ xs.length*(19*den.length+17)+2 ∧
      Eval command t (frame (data regs 0 den.length 0) xs.reverse [])
        (ready regs' (SmallDivisor.divideWord den xs).2.length den.length []
          (SmallDivisor.divideWord den xs).1) := by
  obtain ⟨t,rs,ht,_,he⟩ := loop_eval regs den xs.reverse [] [] hd
  rw [scan_reverse] at he
  have hp := peek_eval regs 0 den.length xs.reverse []
  exact ⟨1+t,rs,by simp at ht; omega,Eval.seq hp he⟩

/-- Expose the actual output stacks, with numerical division and modulus.
The divisor is positive; malformed or zero-divisor input is not admitted. -/
/-- Exact fixed-width quotient from the existing measured division.
The binary dividend and positive unary divisor are the admitted operands;
the backend is responsible for loading and orientation. Both quotient
and remainder are returned by the same command, not two divisions. -/
theorem command_encoded (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool)
    (hd : 0 < den.length) :
    ∃ t out, t ≤ xs.length*(19*den.length+17)+2 ∧
      Eval command t (frame (data regs 0 den.length 0) xs.reverse []) out ∧
      out.stacks 4 = encodeCoord xs.length (decodeCoord xs / den.length) ∧
      out.stacks 0 = List.replicate (decodeCoord xs % den.length) true ∧
      out.stacks 1 = List.replicate den.length true ∧ out.stacks 2 = [] ∧ out.stacks 3 = [] := by
  obtain ⟨t,rs,ht,he⟩ := command_eval regs den xs hd
  have hv := SmallDivisor.divide_value den xs hd
  have hs := SmallDivisor.divide_spec den xs hd
  dsimp only at hs
  rw [← SmallDivisor.divide_projection] at he
  refine ⟨t,_,ht,he,?_,?_,rfl,rfl,rfl⟩
  · exact word_eq_of_width_value xs.length (SmallDivisor.divide den xs).quotient
      (decodeCoord xs / den.length) hs.2.2.1 hv.1
  · change List.replicate (SmallDivisor.divide den xs).remainder.length true = _
    rw [hv.2]

theorem command_value (regs : Fin 4 → Bool) (den : List Unit) (xs : List Bool) (hd : 0 < den.length) :
    ∃ t out, t ≤ xs.length*(19*den.length+17)+2 ∧
      Eval command t (frame (data regs 0 den.length 0) xs.reverse []) out ∧
      decodeCoord (out.stacks 4) = decodeCoord xs / den.length ∧
      out.stacks 0 = List.replicate (decodeCoord xs % den.length) true ∧
      out.stacks 1 = List.replicate den.length true ∧ out.stacks 2 = [] ∧ out.stacks 3 = [] := by
  obtain ⟨t,out,ht,he,hq,hr,hy,hz,hi⟩ := command_encoded regs den xs hd
  have hv := SmallDivisor.divide_value den xs hd
  have hs := SmallDivisor.divide_spec den xs hd
  dsimp only at hs
  have hword : encodeCoord xs.length (decodeCoord xs / den.length) =
      (SmallDivisor.divide den xs).quotient :=
    (word_eq_of_width_value _ _ _ hs.2.2.1 hv.1).symm
  rw [hword] at hq
  exact ⟨t,out,ht,he,hq.trans hv.1,hr,hy,hz,hi⟩

#print axioms command_encoded

#print axioms command_value
#print axioms widen_eval
#print axioms loop_eval
#print axioms scan_reverse
#print axioms command_eval
end GIR.Complexity.DivisionMachine
