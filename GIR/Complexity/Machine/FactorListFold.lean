import GIR.Complexity.Machine.ProductFactorStep
import GIR.Complexity.Machine.OrderedPolynomialFold

/-! Iterate an actual framed list of factors, using the measured product
step and disjoint iterator ports. Factor words are read from stack 52,
not injected between calls. Factor generation and loading this list
remain separate producer obligations. -/
namespace GIR.Complexity.FactorListFold
open GIR.Algebra
open OAI.Algorithms.SubexponentialSAT
open BitProgram StructuredCalls ProgramEncoding
open MeasuredPolynomialFold (encodeTerm)
open CoarseSimulation

abbrev Data := StructuredProgram.State 71 53
abbrev Code := Cmd 71 53
abbrev Pair := Poly × Poly

def regs : Fin 68 → Fin 71 := Fin.castAdd 3
def stackMap : Fin 52 → Fin 53 := Fin.castAdd 1
theorem regs_inj : Function.Injective regs := Fin.castAdd_injective 68 3
theorem stacks_inj : Function.Injective stackMap := Fin.castAdd_injective 52 1
def view (d : Data) := projectState regs stackMap d

def ports : RecordPrograms.Ports 71 53 where
  tag := 68
  present := 69
  found := 70
  source := 52
  payload := 46
  tag_ne_present := by decide
  found_ne_tag := by decide
  found_ne_present := by decide
  source_ne_payload := by decide

def encode (p : Poly) : List Bool := encodeRecords (p.map encodeTerm)
def step (a : Pair) (q : Poly) : Pair := (q,mul a.2 q)
def relation (d : Data) (a : Pair) : Prop :=
  MeasuredPolynomialProduct.ready a.1 (view d) a.2 ∧ (view d).stacks 51 = []

def callback : Code := liftCommand ProductFactorStep.command 0 0 regs stackMap
def command : Code := RecordPrograms.iterate ports callback
def allowance (A M : Nat) : Nat := 11*A+15+productResourceAllowance M

/-- Reader has physically installed the reversed factor on the staging
port; all other multiplication inputs and workspaces are unchanged. -/
theorem reader_projection (base : Data) (q : Poly) (tail : List Bool) :
    view (RecordPrograms.state ports base false true false tail (encode q).reverse) =
      ProductHandoff.staged (view base) q := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    change (RecordPrograms.state ports base false true false tail (encode q).reverse).regs
      (regs i) = base.regs (regs i)
    apply RecordPrograms.state_register_frame
    · intro h
      have hh := congrArg (fun j : Fin 71 => j.val) h
      change i.val = 68 at hh
      omega
    · intro h
      have hh := congrArg (fun j : Fin 71 => j.val) h
      change i.val = 69 at hh
      omega
    · intro h
      have hh := congrArg (fun j : Fin 71 => j.val) h
      change i.val = 70 at hh
      omega
  · funext i
    by_cases hi : i = 46
    · subst i
      change (RecordPrograms.state ports base false true false tail (encode q).reverse).stacks
        46 = (Function.update (view base).stacks 46 (encode q).reverse) 46
      rw [Function.update_self]
      exact RecordPrograms.state_payload ports base false true false tail (encode q).reverse
    · have h52 : stackMap i ≠ ports.source := by
        intro h
        have hh := congrArg (fun j : Fin 53 => j.val) h
        change i.val = 52 at hh
        omega
      have h46 : stackMap i ≠ ports.payload := by
        intro h
        apply hi
        apply Fin.ext
        have hh := congrArg (fun j : Fin 53 => j.val) h
        exact hh
      change (RecordPrograms.state ports base false true false tail (encode q).reverse).stacks
        (stackMap i) = (Function.update (view base).stacks 46 (encode q).reverse) i
      rw [RecordPrograms.state_stack_frame ports base false true false tail _ _ h52 h46]
      simp [hi,view,projectState]

theorem view_embed (frame : Data) (a : PairReplay.Data) :
    view (embedState regs stackMap frame a) = a := by
  apply congrArg₂ StructuredProgram.State.mk
  · funext i
    exact embedState_register regs stackMap frame a regs_inj i
  · funext i
    exact embedState_stack regs stackMap frame a stacks_inj i

/-- A real factor callback, including the reader's exact cursor frame.
The old and new polynomial encodings have explicit storage allowances. -/
theorem callback_eval (W D E B M A : Nat) (old p q : Poly) (base : Data)
    (hbase : relation base (old,p)) (tail : List Bool)
    (hp : KeysWithin (BoundedKey W D) p) (hnp : (keys p).Nodup)
    (hq : KeysWithin (BoundedKey W E) q) (hnq : (keys q).Nodup)
    (hmp : coefficientMass p ≤ 2^B) (hmq : coefficientMass q ≤ 2^B)
    (hm : coefficientMass p*coefficientMass q ≤ 2^B)
    (hw : W ≤ M) (hh : upperExponent (D+E) ≤ M) (hb : B ≤ M)
    (hs : (D+E+1)^W ≤ M)
    (ho : (encode old).length ≤ A) (hl : (encode p).length ≤ A)
    (hr : (encode q).length ≤ A) :
    ∃ t next, t ≤ allowance A M ∧ relation next (q,mul p q) ∧
      Eval callback t
        (RecordPrograms.state ports base false true false tail (encode q).reverse)
        (RecordPrograms.state ports next false true false tail []) := by
  let frame := RecordPrograms.state ports base false true false tail (encode q).reverse
  obtain ⟨t,a,he,ht,ha,h51,_⟩ :=
    ProductFactorStep.command_eval W D E B M old p q (view base) hbase.1 hbase.2
      hp hnp hq hnq hmp hmq hm hw hh hb hs
  have hframe : view frame = ProductHandoff.staged (view base) q := reader_projection base q tail
  rw [← hframe] at he
  let next := embedState regs stackMap frame a
  have he' := eval_liftCommand_from_state ProductFactorStep.command 0 0
    regs stackMap frame regs_inj stacks_inj he
  have hv : view next = a := view_embed frame a
  have h46 : next.stacks 46 = [] :=
    (embedState_stack regs stackMap frame a stacks_inj 46).trans ha.2.2.2.1
  have h52 : next.stacks 52 = tail := by
    rw [show next.stacks 52 = frame.stacks 52 from
      embedState_stack_frame regs stackMap frame a 52 (by
        rintro ⟨i,hi⟩
        have hv : (stackMap i).val < 52 := i.isLt
        rw [hi] at hv
        omega)]
    exact RecordPrograms.state_source ports base false true false tail (encode q).reverse
  have hreg (i : Fin 71) (hi : 68 ≤ i.val) : next.regs i = frame.regs i := by
    apply embedState_register_frame
    rintro ⟨j,hj⟩
    have hv : (regs j).val < 68 := j.isLt
    rw [hj] at hv
    omega
  have hstate : RecordPrograms.state ports next false true false tail [] = next :=
    RecordPrograms.state_eq_self ports next false true false tail []
      ((hreg 68 (by decide)).trans (RecordPrograms.state_tag ports base false true false tail (encode q).reverse))
      ((hreg 69 (by decide)).trans (RecordPrograms.state_present ports base false true false tail (encode q).reverse))
      ((hreg 70 (by decide)).trans (RecordPrograms.state_found ports base false true false tail (encode q).reverse)) h52 h46
  refine ⟨t+1,next,?_,?_,?_⟩
  · change t ≤ 2*(encode old).length+3*(encode q).length+
      6*(encode p).length+14+productResourceAllowance M at ht
    unfold allowance
    omega
  · change MeasuredPolynomialProduct.ready q (view next) (mul p q) ∧
      (view next).stacks 51 = []
    rw [hv]
    exact ⟨ha,h51⟩
  · rw [hstate]
    exact he'

/-- Admit resources only at actual ordered factor prefixes, with no
closure under arbitrary repeated multiplication. -/
def PrefixResources (W M A : Nat) (fs : List Poly) (initial : Pair) : Prop :=
  ∀ pre q rest, fs = pre++q::rest →
    let a := pre.foldl step initial
    ∃ D E B : Nat,
      KeysWithin (BoundedKey W D) a.2 ∧ (keys a.2).Nodup ∧
      KeysWithin (BoundedKey W E) q ∧ (keys q).Nodup ∧
      coefficientMass a.2 ≤ 2^B ∧ coefficientMass q ≤ 2^B ∧
      coefficientMass a.2*coefficientMass q ≤ 2^B ∧
      W ≤ M ∧ upperExponent (D+E) ≤ M ∧ B ≤ M ∧ (D+E+1)^W ≤ M ∧
      (encode a.1).length ≤ A ∧ (encode a.2).length ≤ A ∧ (encode q).length ≤ A

theorem prefix_contract (W M A : Nat) (fs : List Poly) (initial : Pair)
    (h : PrefixResources W M A fs initial) :
    OrderedPolynomialFold.PrefixContract ports callback encode step relation
      (fun _ => allowance A M) fs initial := by
  intro pre q rest hsplit base tail hbase
  obtain ⟨D,E,B,hp,hnp,hq,hnq,hmp,hmq,hm,hw,hh,hb,hs,ho,hl,hr⟩ :=
    h pre q rest hsplit
  exact callback_eval W D E B M A _ _ q base hbase tail hp hnp hq hnq
    hmp hmq hm hw hh hb hs ho hl hr

theorem fold_second (fs : List Poly) (initial : Pair) :
    (fs.foldl step initial).2 = fs.foldl mul initial.2 := by
  induction fs generalizing initial with
  | nil => rfl
  | cons q qs ih => exact ih (step initial q)

/-- A single fixed machine consumes all the actual serialized factors
and leaves their product in the multiplication accumulator. The
physical input still contains the factor list, not the original CNF. -/
theorem command_eval (W M A : Nat) (fs : List Poly) (initial : Pair)
    (base : Data) (hbase : relation base initial)
    (h : PrefixResources W M A fs initial)
    (hwidth : ∀ q ∈ fs, (encode q).length ≤ A)
    (v pr f : Bool) :
    ∃ t next, t ≤ 3+(6*A+allowance A M+7)*fs.length ∧
      relation next (fs.foldl step initial) ∧
      Eval command t
        (RecordPrograms.state ports base v pr f (encodeRecords (fs.map encode)) [])
        (RecordPrograms.state ports next false true false [] []) ∧
      next.stacks 0 = encode (fs.foldl mul initial.2) := by
  obtain ⟨t,next,ht,hn,he⟩ := OrderedPolynomialFold.iterate_eval ports callback
    encode step relation (fun _ => allowance A M) fs initial
    (prefix_contract W M A fs initial h) [] base hbase v pr f
  rw [List.append_nil] at he
  have hc := MeasuredPolynomialFold.budget_le encode (fun _ : Poly => allowance A M)
    fs A (allowance A M) hwidth (by intros; rfl)
  have hout := hn.1.1.1
  change next.stacks 0 = encodeRecords (InsertionRecordIterator.records
    (fs.foldl step initial).2) at hout
  rw [ProductFactorStep.records_eq,fold_second] at hout
  exact ⟨t,next,by omega,hn,he,hout⟩

#print axioms reader_projection
#print axioms callback_eval
#print axioms prefix_contract
#print axioms command_eval
end GIR.Complexity.FactorListFold
