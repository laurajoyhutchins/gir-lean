/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted from the existing PolyTWitness closure modules, retaining explicit
label intervals. No change to the encoded operation or polynomial contract.
-/
import GIR.Complexity.Composition.NumberedPolyTWitness
import GIR.Complexity.Composition.PolyTWitnessFold

namespace Groundwork.NumberedPolyTWitness
open TM LabelCode Turing
variable {α β γ δ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc ε]

def elim {f : α → β} (w : NumberedPolyTWitness f) : PolyTWitness.Bounds f :=
  w.witness.elim

/-- Retain the exact original fold witness and derive its label interval
from the init, body, and final projection used in that witness. -/
def foldl {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ}
    (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    {tB : Nat → Nat} (htB : PBWitness tB)
    (hB : ∀ x (k : Nat), len (((l x).take k).foldl (g x) (a x)) ≤ tB (len x)) :
    NumberedPolyTWitness (fun x => (l x).foldl (g x) (a x)) := by
  let hh : NumberedPolyTWitness fun p : ε × α × γ => (p.2.1, g p.2.1 p.2.2 p.1) :=
    prodMk (fst (snd id')) (comp (g := fun p : ε × α × γ => (p.2.1, p.2.2, p.1)) hg
      (prodMk (fst (snd id')) (prodMk (snd (snd id')) (fst id'))))
  let h0 : NumberedPolyTWitness fun x => (l x, (x, a x)) := prodMk hl (prodMk id' ha)
  let h1 : NumberedPolyTWitness fun s : α × γ => s.2 := snd id'
  let body := sum (sum (sum (sum (sum (sum move move) unit) move) consCode) hh.labels) move
  exact ⟨PolyTWitness.foldl hl.witness ha.witness hg.witness htB hB,
    sum (sum (sum h0.labels unconsCode) (sum unit body)) h1.labels⟩

/-- The fold when every step adds at most b(len x) to the length, b a polynomial bound. -/
def foldl_add {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ} (hl : NumberedPolyTWitness l) (ha : NumberedPolyTWitness a)
    (hg : NumberedPolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    {b : Nat → Nat} (hb : PBWitness b)
    (hB : ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + b (len x)) :
    NumberedPolyTWitness (fun x => (l x).foldl (g x) (a x)) := by
  obtain ⟨-, tl, htl, -, -, hll⟩ := hl.elim
  obtain ⟨-, ta, hta, -, -, hla⟩ := ha.elim
  refine foldl hl ha hg (hta.add (htl.mul hb)) (fun x k => ?_)
  have key : ∀ (r : List ε) (c : γ), (∀ e ∈ r, e ∈ l x) → len (r.foldl (g x) c) ≤ len c + r.length * b (len x) := by
    intro r
    induction r with
    | nil => intro c _; simp
    | cons e r ih =>
      intro c hr
      have h1 := ih (g x c e) fun e' he' => hr e' (List.mem_cons_of_mem _ he')
      have h2 := hB x c e (hr e List.mem_cons_self)
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := key ((l x).take k) (a x) fun e he => List.mem_of_mem_take he
  have h2 : ((l x).take k).length * b (len x) ≤ tl (len x) * b (len x) :=
    Nat.mul_le_mul_right _ (((List.length_take_le' _ _).trans (length_le_len _)).trans (hll x))
  have h3 := hla x
  change _ ≤ ta (len x) + tl (len x) * b (len x)
  omega

end Groundwork.NumberedPolyTWitness
