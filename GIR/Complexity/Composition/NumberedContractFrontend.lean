import GIR.Complexity.Composition.PolyTWitnessNatMore
import GIR.Complexity.Composition.ConstructiveHost

/-! Data-valued certificates of the existing contract input and wide branch.
The scanner growth proof is reused directly; no reference count is called. -/
namespace GIR.Complexity.ContractInput
open Groundwork GIR.Contract.V1 PolyTWitness

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def scan_numbered : PolyTWitness (fun p : State × Bool => scan p.1 p.2) := by
  let s : PolyTWitness (fun p : State × Bool => p.1) := fst id'
  let b : PolyTWitness (fun p : State × Bool => p.2) := snd id'
  let m := fst s
  let n := fst (snd s)
  let r := fst (snd (snd s))
  let k := fst (snd (snd (snd s)))
  let t := fst (snd (snd (snd (snd s))))
  let rowW := fst (snd (snd (snd (snd (snd s)))))
  let rows := snd (snd (snd (snd (snd (snd s)))))
  let rt := tail r
  let kt := tail k
  let w := (ite' (decide_eq m (const 5)) s (ite' (decide_eq m (const 4)) (cond' (isEmpty kt) (prodMk (cond' (isEmpty rt) (const 5) (const 2)) (prodMk n (prodMk rt (prodMk (const []) (prodMk (const []) (prodMk (const []) (cons' (cons' (prodMk t b) rowW) rows))))))) (prodMk (const 3) (prodMk n (prodMk r (prodMk kt (prodMk (const []) (prodMk (cons' (prodMk t b) rowW) rows))))))) (cond' b (prodMk m (prodMk n (prodMk r (prodMk k (prodMk (cons' (const true) t) (prodMk rowW rows)))))) (ite' (decide_eq m (const 0)) (prodMk (const 1) (prodMk t (prodMk r (prodMk k (prodMk (const []) (prodMk rowW rows)))))) (ite' (decide_eq m (const 1)) (prodMk (cond' (isEmpty t) (const 5) (const 2)) (prodMk n (prodMk t (prodMk k (prodMk (const []) (prodMk rowW rows)))))) (ite' (decide_eq m (const 2)) (cond' (isEmpty t) (prodMk (cond' (isEmpty rt) (const 5) (const 2)) (prodMk n (prodMk rt (prodMk (const []) (prodMk (const []) (prodMk (const []) (cons' (const []) rows))))))) (prodMk (const 3) (prodMk n (prodMk r (prodMk t (prodMk (const []) (prodMk rowW rows))))))) (prodMk (const 4) (prodMk n (prodMk r (prodMk k (prodMk t (prodMk rowW rows))))))))))))
  let nextDigit := prodMk (const 3) (prodMk n (prodMk r (prodMk k (prodMk (cons' b t) (prodMk rowW rows)))))
  let marker := prodMk (cond' b (const 6) (const 4)) (prodMk n (prodMk r (prodMk k (prodMk t (prodMk rowW rows)))))
  let w := ite' (decide_eq m (const 6)) nextDigit (ite' (decide_eq m (const 3)) marker w)
  refine w.congr ?_
  intro p
  dsimp [scan, s, b, m, n, r, k, t, rowW, rows, rt, kt, nextDigit, marker]
  repeat' split <;> simp_all

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem ofBits_eq_ofWord (w : Word) : w.foldr Nat.bit 0 = ofWord w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.foldr_cons, ih, ofWord, Nat.bit_val, Nat.add_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def project_numbered : PolyTWitness project := by
  unfold project
  exact prodMk (length (fst (snd id')))
    (map (f := fun (_ : State) c => c.reverse.map fun l => (ofWord l.1.reverse,l.2))
      (map (f := fun (_ : State × List BufferedLiteral) l => (ofWord l.1.reverse,l.2))
        (prodMk ((ofBits (reverse (fst (snd id')))).congr (fun p => ofBits_eq_ofWord p.2.1.reverse)) (snd (snd id')))
        (reverse (snd id')))
      (reverse (snd (snd (snd (snd (snd (snd id'))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def parse_numbered : PolyTWitness parse := by
  let h : PolyTWitness (fun w : Word => w.foldl scan initial) :=
    foldl_add (g := fun (_ : Word) => scan) id' (const initial)
      (comp scan_numbered (snd id')) (PBWitness.const 40)
      (fun _ s b _ => scan_growth s b)
  exact comp (g := fun w : Word => w.foldl scan initial) project_numbered h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def narrow_numbered : PolyTWitness narrow :=
  all (decide_le (length (snd id')) (const 3)) (snd id')

end GIR.Complexity.ContractInput

namespace GIR.Complexity.RawCounter
open Groundwork GIR.Contract.V1 ContractInput PolyTWitness

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def evalRaw_numbered : PolyTWitness (fun p : Raw × Word => evalRaw p.1 p.2) := by
  unfold evalRaw
  exact all
    (any
      (beq' (optionGetD (getElem? (snd (fst (fst id'))) (fst (snd id'))) (const false))
        (snd (snd id')))
      (snd id'))
    (snd (fst id'))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def tally_numbered : PolyTWitness (fun p : Raw × List Word => tally p.1 p.2) :=
  length (filter (comp evalRaw_numbered (prodMk (fst (fst id')) (snd id'))) (snd id'))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def expand_numbered : PolyTWitness expand :=
  flatMap (cons' (cons' (const false) (snd id'))
    (cons' (cons' (const true) (snd id')) (const []))) id'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
@[instance_reducible] def wide_numbered : IsPolyTWitness wide := by
  refine {
    enc := inferInstanceAs (Enc WideState)
    carried := inferInstanceAs (Carried WideState)
    init := ?_
    step := ?_
    out := ?_ }
  · change PolyTWitness wideInit
    exact prodMk id' (prodMk (fst id') (const [[]]))
  · change PolyTWitness wideStep
    unfold wideStep
    exact prodMk (fst id') (prodMk (pred (fst (snd id'))) (comp expand_numbered (snd (snd id'))))
  · change PolyTWitness wideOut
    unfold wideOut
    exact ite' (decide_eq (fst (snd id')) (const 0))
      (some' (comp (g := fun s : WideState => (s.1,s.2.2)) tally_numbered
        (prodMk (fst id') (snd (snd id'))))) (const none)

end GIR.Complexity.RawCounter

namespace GIR.Complexity.PolyTContractCounter
open Groundwork GIR.Contract.V1 ContractInput PolyTWitness

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def ambient_numbered : PolyTWitness ambient :=
  map (const ()) (takeWhile (snd id') id')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def entry_numbered : PolyTWitness entry :=
  prodMk ambient_numbered (snd parse_numbered)

end GIR.Complexity.PolyTContractCounter

namespace GIR.Complexity.ContractAnswer
open Groundwork GIR.Contract.V1 PolyTWitness

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def answer_numbered : PolyTWitness answer :=
  ite' (decide_eq id' (const 0)) (const [false]) (bits id')

end GIR.Complexity.ContractAnswer
