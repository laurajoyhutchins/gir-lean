import GIR.Complexity.Composition.NumberedWitnessNatMore
import GIR.Complexity.Composition.ConstructiveHost

/-! Data-valued certificates of the existing contract input and wide branch.
The scanner growth proof is reused directly; no reference count is called. -/
namespace GIR.Complexity.ContractInput
open Groundwork GIR.Contract.V1 NumberedPolyTWitness
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def scan_numbered : NumberedPolyTWitness (fun p : State × Bool => scan p.1 p.2) := by
  let s : NumberedPolyTWitness (fun p : State × Bool => p.1) := fst id'
  let b : NumberedPolyTWitness (fun p : State × Bool => p.2) := snd id'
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
  refine w.congr ?_
  intro p
  dsimp [scan, s, b, m, n, r, k, t, rowW, rows, rt, kt]
  repeat' split <;> simp_all

def project_numbered : NumberedPolyTWitness project := by
  unfold project
  exact prodMk (length (fst (snd id')))
    (map (f := fun (_ : State) c => c.reverse.map fun l => (l.1.length,l.2))
      (map (f := fun (_ : State × List ULiteral) l => (l.1.length,l.2))
        (prodMk (length (fst (snd id'))) (snd (snd id')))
        (reverse (snd id')))
      (reverse (snd (snd (snd (snd (snd (snd id'))))))))

def parse_numbered : NumberedPolyTWitness parse := by
  let h : NumberedPolyTWitness (fun w : Word => w.foldl scan initial) :=
    foldl_add (g := fun (_ : Word) => scan) id' (const initial)
      (comp scan_numbered (snd id')) (PBWitness.const 40)
      (fun _ s b _ => scan_growth s b)
  exact comp (g := fun w : Word => w.foldl scan initial) project_numbered h

def narrow_numbered : NumberedPolyTWitness narrow :=
  all (decide_le (length (snd id')) (const 3)) (snd id')

end GIR.Complexity.ContractInput

namespace GIR.Complexity.RawCounter
open Groundwork GIR.Contract.V1 ContractInput NumberedPolyTWitness

def evalRaw_numbered : NumberedPolyTWitness (fun p : Raw × Word => evalRaw p.1 p.2) := by
  unfold evalRaw
  exact all
    (any
      (beq' (optionGetD (getElem? (snd (fst (fst id'))) (fst (snd id'))) (const false))
        (snd (snd id')))
      (snd id'))
    (snd (fst id'))

def tally_numbered : NumberedPolyTWitness (fun p : Raw × List Word => tally p.1 p.2) :=
  length (filter (comp evalRaw_numbered (prodMk (fst (fst id')) (snd id'))) (snd id'))

def expand_numbered : NumberedPolyTWitness expand :=
  flatMap (cons' (cons' (const false) (snd id'))
    (cons' (cons' (const true) (snd id')) (const []))) id'

def wide_numbered : NumberedStepped wide := by
  refine { enc := inferInstanceAs (Enc WideState),
    carried := inferInstanceAs (Carried WideState), init := ?_, step := ?_, out := ?_ }
  · change NumberedPolyTWitness wideInit
    exact prodMk id' (prodMk (fst id') (const [[]]))
  · change NumberedPolyTWitness wideStep
    unfold wideStep
    exact prodMk (fst id') (prodMk (pred (fst (snd id'))) (comp expand_numbered (snd (snd id'))))
  · change NumberedPolyTWitness wideOut
    unfold wideOut
    exact ite' (decide_eq (fst (snd id')) (const 0))
      (some' (comp (g := fun s : WideState => (s.1,s.2.2)) tally_numbered
        (prodMk (fst id') (snd (snd id'))))) (const none)

end GIR.Complexity.RawCounter

namespace GIR.Complexity.PolyTContractCounter
open Groundwork GIR.Contract.V1 ContractInput NumberedPolyTWitness

def ambient_numbered : NumberedPolyTWitness ambient :=
  map (const ()) (takeWhile (snd id') id')

def entry_numbered : NumberedPolyTWitness entry :=
  prodMk ambient_numbered (snd parse_numbered)

end GIR.Complexity.PolyTContractCounter

namespace GIR.Complexity.ContractAnswer
open Groundwork GIR.Contract.V1 NumberedPolyTWitness

def answer_numbered : NumberedPolyTWitness answer :=
  ite' (decide_eq id' (const 0)) (const [false]) (bits id')

end GIR.Complexity.ContractAnswer
