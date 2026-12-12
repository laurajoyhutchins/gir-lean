import GIR.Complexity.Composition.LabelCode
import GIR.Complexity.Composition.PolyTWitnessCases

/-! Retain the original witness proofs and their label interval codes as
data. These closures never infer a label enumeration from a bare theorem. -/
namespace Groundwork
open TM

structure NumberedPolyTWitness {α β : Type} [Enc α] [Enc β] (f : α → β) where
  witness : PolyTWitness f
  labels : LabelCode witness.fragment.Λ

namespace NumberedPolyTWitness
open LabelCode
variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

def id' : NumberedPolyTWitness (fun x : α => x) :=
  ⟨PolyTWitness.id', unit⟩

def const (b : β) : NumberedPolyTWitness (fun _ : α => b) :=
  ⟨PolyTWitness.const b, sum move unit⟩

def comp {f : β → γ} {g : α → β} (hf : NumberedPolyTWitness f)
    (hg : NumberedPolyTWitness g) : NumberedPolyTWitness (fun x => f (g x)) :=
  ⟨PolyTWitness.comp hf.witness hg.witness, sum hg.labels hf.labels⟩

private def swapCode : LabelCode swapF.Λ := sum (sum (sum move move) move) move
private def consCode : LabelCode consF.Λ :=
  sum (sum (sum (sum (sum move move) unit) move) move) unit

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

end NumberedPolyTWitness
end Groundwork
