import GIR.Complexity.Machine.CoordinatePairWriter

/-! P08: a fixed measured loop over two equally long framed exponent
vectors. Each iteration is the actual paired read/add/emit command.
The accumulator is reversed, with its original tail retained.
The terminators remain on the input cursors until finalization. -/
namespace GIR.Complexity.CoordinateVectorLoop
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
open CoordinatePairWriter (Data Code arithmeticStack stepBudget step_eval)

def peekLeft : Code := RecordPrograms.atom (.peek 8 14 15)
def body : Code := .seq CoordinatePairWriter.step peekLeft
def loop : Code := .while 14 body
def command : Code := .seq peekLeft loop

def budget : List Nat → List Nat → Nat
  | x::xs,y::ys => stepBudget x y+2+budget xs ys
  | _,_ => 1

def ready (d : Data) : Prop :=
  (∀ i : Fin 8, d.stacks (arithmeticStack i) = []) ∧
  d.stacks 10 = [] ∧ d.stacks 11 = []

theorem peekLeft_eval (d : Data) (tag : Bool) (tail : List Bool)
    (h : d.stacks 8 = tag::tail) :
    ∃ e : Data, Eval peekLeft 1 d e ∧ e.stacks = d.stacks ∧ e.regs 14 = tag := by
  let e := (StructuredProgram.Atom.peek (8 : Fin 13) (14 : Fin 16) 15).eval d
  refine ⟨e,.base (.atom _ _),?_,?_⟩
  · rfl
  · simp [e,StructuredProgram.Atom.eval,StructuredProgram.Atom.instr,
      StructuredProgram.State.ofCfg,execInstr,readRegs,h]

theorem peekVector_eval (d : Data) (xs : List Nat) (suffix : List Bool)
    (h : d.stacks 8 = encodeRecords (xs.map binaryNat) ++ suffix) :
    ∃ e : Data, Eval peekLeft 1 d e ∧ e.stacks = d.stacks ∧
      e.regs 14 = decide (xs ≠ []) := by
  cases xs with
  | nil =>
    exact peekLeft_eval d false suffix (by simpa [encodeRecords,Encoding.encodeList] using h)
  | cons x xs =>
    exact peekLeft_eval d true
      (Encoding.frame (binaryNat x) ++ (encodeRecords (xs.map binaryNat) ++ suffix))
      (by simpa [encodeRecords,Encoding.encodeList,List.append_assoc] using h)

/-- Equal length is the physical exponent-width invariant of the
polynomial product. The actual loop reads a tag, not a semantic count.
The proof charges both successful and final failed guards. -/
theorem loop_eval (xs ys : List Nat) (hlen : xs.length = ys.length)
    (d : Data) (leftSuffix rightSuffix : List Bool) (acc : List (List Bool))
    (hl : d.stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix)
    (hr : d.stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix)
    (ha : d.stacks 12 = encodeRecords acc) (hw : ready d)
    (hg : d.regs 14 = decide (xs ≠ [])) :
    ∃ t : Nat, ∃ e : Data, Eval loop t d e ∧ t ≤ budget xs ys ∧
      e.stacks 8 = false :: leftSuffix ∧ e.stacks 9 = false :: rightSuffix ∧
      e.stacks 12 = encodeRecords
        (((List.zipWith (·+·) xs ys).map binaryNat).reverse ++ acc) ∧ ready e := by
  induction xs generalizing ys d acc with
  | nil =>
    cases ys with
    | nil =>
      refine ⟨1,d,Eval.while_false (by simpa using hg),by rfl,?_,?_,?_,hw⟩
      · simpa [encodeRecords,Encoding.encodeList] using hl
      · simpa [encodeRecords,Encoding.encodeList] using hr
      · simpa using ha
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      let lt := encodeRecords (xs.map binaryNat) ++ leftSuffix
      let rt := encodeRecords (ys.map binaryNat) ++ rightSuffix
      have hl' : d.stacks 8 = true :: (Encoding.frame (binaryNat x) ++ lt) := by
        simpa [lt,encodeRecords,Encoding.encodeList,List.append_assoc] using hl
      have hr' : d.stacks 9 = true :: (Encoding.frame (binaryNat y) ++ rt) := by
        simpa [rt,encodeRecords,Encoding.encodeList,List.append_assoc] using hr
      obtain ⟨t,a,ht,htb,ha8,ha9,ha12,haw,ha10,ha11⟩ :=
        step_eval d x y lt rt hl' hr' hw.1 hw.2.1 hw.2.2
      obtain ⟨b,hb,hbs,hbg⟩ := peekVector_eval a xs leftSuffix ha8
      have hb8 : b.stacks 8 = lt := by rw [hbs,ha8]
      have hb9 : b.stacks 9 = rt := by rw [hbs,ha9]
      have hb12 : b.stacks 12 = encodeRecords (binaryNat (x+y)::acc) := by
        rw [hbs,ha12,ha]
        rfl
      have hbw : ready b := by
        unfold ready
        rw [hbs]
        exact ⟨haw,ha10,ha11⟩
      obtain ⟨u,e,hu,hub,he8,he9,he12,hew⟩ :=
        ih ys hlen' b (binaryNat (x+y)::acc) hb8 hb9 hb12 hbw hbg
      have hguard : d.regs 14 = true := by simpa using hg
      refine ⟨t+1+u+1,e,Eval.while_true hguard (ht.seq hb) hu,?_,
        he8,he9,?_,hew⟩
      · simp only [budget]
        omega
      · simpa [List.zipWith,List.reverse_cons,List.append_assoc] using he12

theorem command_eval (xs ys : List Nat) (hlen : xs.length = ys.length)
    (d : Data) (leftSuffix rightSuffix : List Bool) (acc : List (List Bool))
    (hl : d.stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix)
    (hr : d.stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix)
    (ha : d.stacks 12 = encodeRecords acc) (hw : ready d) :
    ∃ t : Nat, ∃ e : Data, Eval command t d e ∧ t ≤ budget xs ys+1 ∧
      e.stacks 8 = false :: leftSuffix ∧ e.stacks 9 = false :: rightSuffix ∧
      e.stacks 12 = encodeRecords
        (((List.zipWith (·+·) xs ys).map binaryNat).reverse ++ acc) ∧ ready e := by
  obtain ⟨a,hp,hs,hg⟩ := peekVector_eval d xs leftSuffix hl
  have h8 : a.stacks 8 = encodeRecords (xs.map binaryNat) ++ leftSuffix := by rw [hs,hl]
  have h9 : a.stacks 9 = encodeRecords (ys.map binaryNat) ++ rightSuffix := by rw [hs,hr]
  have h12 : a.stacks 12 = encodeRecords acc := by rw [hs,ha]
  have hready : ready a := by unfold ready at *; rw [hs]; exact hw
  obtain ⟨t,e,he,ht,hout⟩ := loop_eval xs ys hlen a leftSuffix rightSuffix acc h8 h9 h12 hready hg
  exact ⟨1+t,e,hp.seq he,by omega,hout⟩

#print axioms peekLeft_eval
#print axioms peekVector_eval
#print axioms loop_eval
#print axioms command_eval
end GIR.Complexity.CoordinateVectorLoop
