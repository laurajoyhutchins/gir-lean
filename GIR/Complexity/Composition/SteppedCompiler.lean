import GIR.Complexity.Composition.LabelCode
import GIR.Complexity.Composition.PolyTWitnessCases
import StepMachines.Prog.Stepped

/-! Output composition of the canonical stepped-machine witness. -/
namespace Groundwork.IsPolyTWitness

open PolyTWitness
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

/-- Map a result through the existing typed output function; the state,
initialization and step instructions are unchanged. -/
def mapOut {M : Stepped α β} (w : IsPolyTWitness M)
    {f : β → γ} (wf : PolyTWitness f) :
    IsPolyTWitness (M.mapOut f) := by
  letI : Enc M.σ := w.enc
  refine { enc := w.enc, carried := w.carried, init := w.init, step := w.step, out := ?_ }
  exact (optionElim w.out (const none) (some' (comp wf (snd id')))).congr
    (fun s => by change (M.out s).elim none (fun b => some (f b)) = (M.out s).map f; cases M.out s <;> rfl)

end Groundwork.IsPolyTWitness
