import GIR.Counting.MaskEnumeration
import GIR.Complexity.Enumeration.EnumerationAccounting
import GIR.Geography.PreparedView
import OAI.Algorithms.SubexponentialSAT.StructuredCalls

/-! Fixed-stack enumeration control. No advice vector list, rejected-mask scan,
or data-dependent program is constructed. The callback is an actual linked
command. The caller must prove its frame and cost contract. -/
namespace GIR.Complexity.ProducerControl
open OAI.Algorithms.SubexponentialSAT
open StructuredCalls
open GIR.Counting GIR.RobustRetrieval GIR.Geography

structure Ports (r s : Nat) where
  value : Fin r
  present : Fin r
  down : Fin r
  running : Fin r
  remaining : Fin s
  budget : Fin s
  prefix : Fin s

def atom {r s : Nat} (a : StructuredProgram.Atom r s) : Cmd r s :=
  .base (.atom a)

def seqs {r s : Nat} : List (Cmd r s) → Cmd r s
  | [] => .base .skip
  | c::cs => .seq c (seqs cs)

def init {r s : Nat} (p : Ports r s) : Cmd r s :=
  seqs [atom (.set p.down true), atom (.set p.running true)]

/-- Enter a false child, or service the current leaf. Depth is a unary
stack of true bits; prefix has the most recent coordinate on top. -/
def maskDown {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  seqs [atom (.pop p.remaining p.value p.present),
    .ite p.present
      (seqs [atom (.set p.value false), atom (.push p.prefix p.value)])
      (seqs [leaf, atom (.set p.down false)])]

/-- After a false child, take its true sibling only if the remaining
weight allowance is nonzero. Leaving a true child restores the allowance.
Leaving either child restores one unary depth marker. -/
def maskUp {r s : Nat} (p : Ports r s) : Cmd r s :=
  let restoreDepth := seqs [atom (.set p.value true), atom (.push p.remaining p.value)]
  seqs [atom (.pop p.prefix p.value p.present),
    .ite p.present
      (.ite p.value
        (seqs [restoreDepth, atom (.push p.budget p.value)])
        (seqs [atom (.peek p.budget p.value p.present),
          .ite p.present
            (seqs [atom (.pop p.budget p.value p.present),
              atom (.set p.value true), atom (.push p.prefix p.value),
              atom (.set p.down true)])
            restoreDepth]))
      (atom (.set p.running false))]

def maskBody {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  .ite p.down (maskDown p leaf) (maskUp p)

/-- Input: unary width and cap, empty prefix. Output: those same unary
words and empty prefix. At a leaf the callback sees the reversed mask.
The callback must preserve the three stack ports and running bit. -/
def masks {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  .seq (init p) (.while p.running (maskBody p leaf))

/-- A radix m occupies m true bits followed by a false delimiter.
The live cursor uses the same format for remaining alternatives and for
the chosen zero-based digit. No Cartesian product is stored. -/
def radixWord (m : Nat) : List Bool := List.replicate m true ++ [false]
def radixWords (ms : List Nat) : List Bool := ms.flatMap radixWord

/-- The first alternative consumes one unary mark. Move the remaining
marks into a frame, leaving the zero digit on the prefix stack. -/
def choiceEnter {r s : Nat} (p : Ports r s) : Cmd r s :=
  seqs [atom (.set p.value false), atom (.push p.budget p.value),
    atom (.push p.prefix p.value),
    atom (.pop p.remaining p.value p.present),
    .while p.value (seqs [atom (.push p.budget p.value),
      atom (.pop p.remaining p.value p.present)])]

def choiceDown {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  seqs [atom (.peek p.remaining p.value p.present),
    .ite p.present
      (seqs [atom (.pop p.remaining p.value p.present),
        .ite p.value (choiceEnter p)
          (seqs [atom (.push p.remaining p.value), atom (.set p.down false)])])
      (seqs [leaf, atom (.set p.down false)])]

/-- All alternatives at this coordinate are exhausted. Reconstruct its
original radix by consuming the current digit, plus its initial mark.
The exhausted frame delimiter has already been removed. -/
def choiceRestore {r s : Nat} (p : Ports r s) : Cmd r s :=
  seqs [atom (.set p.value false), atom (.push p.remaining p.value),
    atom (.set p.value true), atom (.push p.remaining p.value),
    atom (.pop p.prefix p.value p.present),
    .while p.value (seqs [atom (.push p.remaining p.value),
      atom (.pop p.prefix p.value p.present)])]

def choiceUp {r s : Nat} (p : Ports r s) : Cmd r s :=
  seqs [atom (.pop p.budget p.value p.present),
    .ite p.present
      (.ite p.value
        (seqs [atom (.push p.prefix p.value), atom (.set p.down true)])
        (choiceRestore p))
      (atom (.set p.running false))]

def choiceBody {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  .ite p.down (choiceDown p leaf) (choiceUp p)

/-- Input: ordered radix words and two empty cursor stacks.
At a leaf prefix contains the reverse-ordered unary digits.
On exhaustion the radix archive is restored, including empty domains.
The leaf must frame all control ports. -/
def choices {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  .seq (init p) (.while p.running (choiceBody p leaf))

/-- Local assignments use the same pruned controller with cap equal to
the local cluster width, not the global variable count. -/
def assignments {r s : Nat} (p : Ports r s) (leaf : Cmd r s) : Cmd r s :=
  masks p leaf

/-- Static nesting corresponding to the actual SchemeBatches and
schemeClusterSum loops. Each service argument is fixed machine code,
not a Lean function of runtime advice or a cost oracle.
The six controller frames must be disjoint. beginCluster must load
the actual local width into both assignment control words; endCluster
must release those words and perform the outer product update. The
batch and assignment services must preserve all enclosing frames. -/
def producer {r s : Nat} (eta axis gamma mask color assignment : Ports r s)
    (beginBatch beginCluster visitAssignment endCluster endBatch : Cmd r s) : Cmd r s :=
  choices eta (choices axis (choices gamma (masks mask
    (seqs [beginBatch, choices color
      (seqs [beginCluster, assignments assignment visitAssignment, endCluster]),
      endBatch]))))

/-- Cap at least width means exactly the original false-first word order. -/
theorem masks_eq_words (n cap : Nat) (h : n ≤ cap) :
    boundedWeightMasks n cap = words n := by
  induction n generalizing cap with
  | zero => rfl
  | succ n ih =>
    have hc : cap ≠ 0 := by omega
    have h₀ : n ≤ cap := by omega
    have h₁ : n ≤ cap-1 := by omega
    simp [boundedWeightMasks, words, hc, ih cap h₀, ih (cap-1) h₁]

/-- The mathematical assignment callback order is identical to the
existing source-level cluster loop, without an exponential filter. -/
theorem assignments_fold (f : Mask → β → β) (n : Nat) (z : β) :
    foldMasks f n n [] z = (words n).foldl (fun a w => f w a) z := by
  rw [foldMasks_eq_boundedWeightMasks_foldl, masks_eq_words n n (Nat.le_refl n)]
  simp

/-- These are actual prepared-advice radices. A unary zero-based digit is
the corresponding Int itself, not an index into an arbitrary sparse set. -/
def adviceRadices (p : Prepared) : List Nat :=
  p.blocks.flatMap fun b => p.keys.map fun _ => b.length+1

theorem advice_domains (p : Prepared) :
    (adviceRadices p).map (fun m => (List.range m).map Int.ofNat) =
      hintDomains p := by
  unfold adviceRadices hintDomains
  simp [List.map_flatMap, List.map_map, Function.comp_def]

#print axioms masks_eq_words
#print axioms assignments_fold
#print axioms advice_domains
end GIR.Complexity.ProducerControl
