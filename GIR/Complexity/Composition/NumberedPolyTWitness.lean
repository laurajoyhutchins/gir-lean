import GIR.Complexity.Composition.LabelCode
import GIR.Complexity.Composition.PolyTWitnessCases
import StepMachines.Prog.Stepped

/-! Retain the original witness proofs and their label interval codes as
data. These closures never infer a label enumeration from a bare theorem. -/
namespace Groundwork
open TM Turing

structure NumberedPolyTWitness {α β : Type} [Enc α] [Enc β] (f : α → β) where
  witness : PolyTWitness f
  labels : LabelCode witness.fragment.Λ

namespace NumberedPolyTWitness
open LabelCode Enc
variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

/-- Temporary compatibility adapter: obtain a numbered witness from a
fragment that already carries a constructive code. -/
def ofCodedWitness {f : α → β} (w : PolyTWitness f)
    (h : (w.deferred.numbering ()).isSome) : NumberedPolyTWitness f :=
  ⟨w, (w.deferred.numbering ()).get h⟩

def id' : NumberedPolyTWitness (fun x : α => x) :=
  ⟨PolyTWitness.id', unit⟩

def const (b : β) : NumberedPolyTWitness (fun _ : α => b) :=
  ⟨PolyTWitness.const b, sum move unit⟩

def comp {f : β → γ} {g : α → β} (hf : NumberedPolyTWitness f)
    (hg : NumberedPolyTWitness g) : NumberedPolyTWitness (fun x => f (g x)) :=
  ⟨PolyTWitness.comp hf.witness hg.witness, sum hg.labels hf.labels⟩

abbrev swapCode : LabelCode swapF.Λ := LabelCode.swapCode
abbrev consCode : LabelCode consF.Λ := LabelCode.consCode

def prodMk {f : α → β} {g : α → γ} (hf : NumberedPolyTWitness f)
    (hg : NumberedPolyTWitness g) : NumberedPolyTWitness (fun x => (f x, g x)) :=
  ⟨PolyTWitness.prodMk hf.witness hg.witness,
    sum (sum (sum (sum (sum dup hf.labels) swapCode) hg.labels) swapCode) consCode⟩

def some' {f : α → β} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => some (f x)) :=
  ⟨PolyTWitness.some' hf.witness, (prodMk hf (const ())).labels⟩

def congr {f g : α → β} (w : NumberedPolyTWitness f) (h : ∀ x, f x = g x) :
    NumberedPolyTWitness g :=
  ⟨w.witness.congr h, w.labels⟩


abbrev unconsCode : LabelCode unconsF.Λ := LabelCode.unconsCode

def fst {f : α → β × γ} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => (f x).1) :=
  ⟨PolyTWitness.fst hf.witness, sum hf.labels (sum (sum unconsCode swapCode) move)⟩

def snd {f : α → β × γ} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => (f x).2) :=
  ⟨PolyTWitness.snd hf.witness, sum hf.labels (sum unconsCode move)⟩

def of_wd {α' β' : Type} [Enc α'] [Enc β'] {f : α → β}
    (hf : NumberedPolyTWitness f) {g : α' → β'} (φ : α' → α)
    (hφ : ∀ x, wd (φ x) = wd x) (hg : ∀ x, wd (g x) = wd (f (φ x))) :
    NumberedPolyTWitness g :=
  ⟨hf.witness.of_wd φ hφ hg, hf.labels⟩

def inl' {f : α → β} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => (Sum.inl (f x) : β ⊕ γ)) :=
  ⟨PolyTWitness.inl' hf.witness, (prodMk (const false) hf).labels⟩

def inr' {f : α → γ} (hf : NumberedPolyTWitness f) :
    NumberedPolyTWitness (fun x => (Sum.inr (f x) : β ⊕ γ)) :=
  ⟨PolyTWitness.inr' hf.witness, (prodMk (const true) hf).labels⟩

def cons' {f : α → β} {l : α → List β} (hf : NumberedPolyTWitness f)
    (hl : NumberedPolyTWitness l) : NumberedPolyTWitness (fun x => f x :: l x) :=
  ⟨PolyTWitness.cons' hf.witness hl.witness, (prodMk hf hl).labels⟩

def sumCore {f : β → δ} {g : γ → δ} (hf : NumberedPolyTWitness f)
    (hg : NumberedPolyTWitness g) :
    NumberedPolyTWitness (fun s : β ⊕ γ => s.elim f g) :=
  ⟨PolyTWitness.sumCore hf.witness hg.witness,
    sum unconsCode (sum unit (sum hg.labels hf.labels))⟩

def listSplit_poly : NumberedPolyTWitness (PolyT.listSplit : List β → Unit ⊕ β × List β) :=
  ⟨PolyTWitness.listSplit_poly, sum unit (sum (sum unit consCode) (sum unit consCode))⟩

def cond' {c : α → Bool} {f g : α → β} (hc : NumberedPolyTWitness c) (hf : NumberedPolyTWitness f) (hg : NumberedPolyTWitness g) :
    NumberedPolyTWitness (fun x => bif c x then f x else g x) := by
  let h1 : NumberedPolyTWitness (fun p : Bool × α => (bif p.1 then Sum.inr p.2 else Sum.inl p.2 : α ⊕ α)) :=
    of_wd (f := fun p : Bool × α => p) id' id (fun _ => rfl) (fun p => by rcases p with ⟨_ | _, x⟩ <;> rfl)
  exact (comp (sumCore hg hf) (comp h1 (prodMk hc id'))).congr (fun x => by dsimp only; cases c x <;> rfl)
/-- The same for `if … then … else` on a decidable proposition c x. -/
def ite' {c : α → Prop} [DecidablePred c] {f g : α → β} (hc : NumberedPolyTWitness fun x => decide (c x)) (hf : NumberedPolyTWitness f)
    (hg : NumberedPolyTWitness g) : NumberedPolyTWitness (fun x => if c x then f x else g x) :=
  (cond' hc hf hg).congr (fun x => by by_cases h : c x <;> simp [h])
/-- Case distinction on a sum s x; each branch sees the context x and what lies under the tag. -/
def sumElim {s : α → β ⊕ γ} {f : α → β → δ} {g : α → γ → δ} (hs : NumberedPolyTWitness s)
    (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) (hg : NumberedPolyTWitness fun p : α × γ => g p.1 p.2) :
    NumberedPolyTWitness (fun x => (s x).elim (f x) (g x)) := by
  -- a sum is a pair of a bit and a tree; hand the context to what lies under the tag
  let _ : Enc V := ⟨id⟩
  let hd : NumberedPolyTWitness (fun p : (β ⊕ γ) × α =>
      (p.1.elim (fun y => Sum.inl (p.2, y)) (fun z => Sum.inr (p.2, z)) : α × β ⊕ α × γ)) :=
    of_wd (f := fun q : (Bool × V) × α => (q.1.1, (q.2, q.1.2))) (prodMk (fst (fst id')) (prodMk (snd id') (snd (fst id'))))
      (fun p => ((p.1.elim (fun _ => false) (fun _ => true), p.1.elim Enc.toV Enc.toV), p.2))
      (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl) (fun p => by rcases p with ⟨y | z, x⟩ <;> rfl)
  exact (comp (sumCore hf hg) (comp hd (prodMk hs id'))).congr (fun x => by dsimp only; cases s x <;> rfl)
/-- Case distinction on a list l x: it is empty, or it has a first element and a rest; both branches
see the context x. -/
def listCases {l : α → List β} {d : α → γ} {f : α → β → List β → γ} (hl : NumberedPolyTWitness l) (hd : NumberedPolyTWitness d)
    (hf : NumberedPolyTWitness fun p : α × β × List β => f p.1 p.2.1 p.2.2) :
    NumberedPolyTWitness (fun x => match l x with | [] => d x | e :: r => f x e r) :=
  (sumElim (f := fun x _ => d x) (g := fun x q => f x q.1 q.2) (comp listSplit_poly hl) (comp hd (fst id')) hf).congr
    (fun x => by cases l x <;> rfl)
/-- Case distinction on an option o x; both branches see the context x. -/
def optionElim {o : α → Option β} {d : α → γ} {f : α → β → γ} (ho : NumberedPolyTWitness o) (hd : NumberedPolyTWitness d)
    (hf : NumberedPolyTWitness fun p : α × β => f p.1 p.2) : NumberedPolyTWitness (fun x => (o x).elim (d x) (f x)) := by
  -- an option has the tree of the list of its elements
  let h1 : NumberedPolyTWitness (fun x => (o x).toList) :=
    of_wd ho id (fun _ => rfl) (fun x => by show wd (o x).toList = wd (o x); cases o x <;> rfl)
  let h2 : NumberedPolyTWitness fun p : α × β × List β => f p.1 p.2.1 :=
    comp (g := fun p : α × β × List β => (p.1, p.2.1)) hf (prodMk (fst id') (fst (snd id')))
  exact (listCases (f := fun x e _ => f x e) h1 hd h2).congr (fun x => by cases o x <;> rfl)


end NumberedPolyTWitness

/-- All three typed-machine compiler witnesses are data with label codes. -/
abbrev NumberedStepped {α β : Type} [Enc α] [Enc β] (M : Stepped α β) :=
  SteppedWitness @NumberedPolyTWitness M

namespace NumberedStepped

open NumberedPolyTWitness
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- Retain the exact existing fragments and bounds when label enumeration
is not required by the consumer. -/
@[instance_reducible] def toIsPolyTWitness {M : Stepped α β}
    (w : NumberedStepped M) : IsPolyTWitness M :=
  { toSteppedWitness := w.map (fun v => v.witness) }

theorem toIsPolyTWitness_enc {M : Stepped α β} (w : NumberedStepped M) :
    w.toIsPolyTWitness.enc = w.enc := rfl

theorem toIsPolyTWitness_init {M : Stepped α β} (w : NumberedStepped M) :
    letI : Enc M.σ := w.enc
    w.toIsPolyTWitness.init = w.init.witness := rfl

theorem toIsPolyTWitness_step {M : Stepped α β} (w : NumberedStepped M) :
    letI : Enc M.σ := w.enc
    w.toIsPolyTWitness.step = w.step.witness := rfl

theorem toIsPolyTWitness_out {M : Stepped α β} (w : NumberedStepped M) :
    letI : Enc M.σ := w.enc
    w.toIsPolyTWitness.out = w.out.witness := rfl

/-- Map a result through the existing typed output function; the state,
initialization and step instructions are unchanged. -/
def mapOut {M : Stepped α β} (w : NumberedStepped M)
    {f : β → γ} (wf : NumberedPolyTWitness f) :
    NumberedStepped (M.mapOut f) := by
  letI : Enc M.σ := w.enc
  refine { enc := w.enc, carried := w.carried, init := w.init, step := w.step, out := ?_ }
  exact (optionElim w.out (const none) (some' (comp wf (snd id')))).congr
    (fun s => by change (M.out s).elim none (fun b => some (f b)) = (M.out s).map f; cases M.out s <;> rfl)

end NumberedStepped

end Groundwork
