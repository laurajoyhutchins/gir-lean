import GIR.Complexity.Composition.LabelCode
import GIR.Complexity.Composition.PolyTWitnessCases
import StepMachines.Prog.Stepped

/-! Legacy names for the single witness compiler with fragment-owned numbering. -/
namespace Groundwork
open TM Turing

/-- Legacy spelling only: numbering is part of the canonical fragment. -/
abbrev NumberedPolyTWitness {α β : Type} [Enc α] [Enc β] (f : α → β) :=
  PolyTWitness f

namespace PolyTWitness

variable {α β : Type} [Enc α] [Enc β] {f : α → β}

/-- Temporary identity projection for existing consumers. -/
abbrev witness (w : PolyTWitness f) : PolyTWitness f := w

/-- Number the exact fragment certified by this witness. -/
def labels (w : PolyTWitness f) : LabelCode w.fragment.Λ :=
  w.deferred.numbering ()

end PolyTWitness

namespace NumberedPolyTWitness

export PolyTWitness (id' const comp prodMk some' congr fst snd of_wd inl' inr'
  cons' sumCore listSplit_poly cond' ite' sumElim listCases optionElim witness labels)

abbrev ofCodedWitness {α β : Type} [Enc α] [Enc β] {f : α → β}
    (w : PolyTWitness f) : NumberedPolyTWitness f := w

export LabelCode (swapCode consCode unconsCode)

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
