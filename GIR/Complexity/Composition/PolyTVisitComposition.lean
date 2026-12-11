import StepMachines.Prog.Stepped
import GIR.Complexity.Asymptotics.VisitEnvelope

/-! Reuse the existing typed foldWhile machine. The list of frontier
visits is a proof witness, not an input to the executable machine. -/
namespace GIR.Complexity
open Groundwork Groundwork.Stepped

private theorem sum_constant {τ : Type} (xs : List τ) (B : Nat) :
    (xs.map fun _ => B).sum = xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

/-- One certified bound per visit suffices, including a uniform bound on
all intermediate leaf states. The loop never stores its proof orbit. -/
theorem bounded_foldWhile_runs {α β γ τ : Type} [HasSize τ] [HasSize γ]
    {start : α → Option τ} {nxt : τ → Option τ} {M : Stepped τ β}
    {g : γ → τ → β → γ} {c₀ : α → γ} {a : α} {xs : List τ}
    (ho : Orbit nxt (start a) xs) (v : τ → β) (V T Sx Sc Sm : Nat)
    (hV : xs.length ≤ V)
    (hM : ∀ x ∈ xs, M.Runs x T Sm (v x))
    (hx : ∀ x ∈ xs, size x ≤ Sx)
    (hc : ∀ l, l <+: xs → size (l.foldl (fun c x => g c x (v x)) (c₀ a)) ≤ Sc) :
    (foldWhile start nxt M g c₀).Runs a (V*(T+1)) (Sx+Sc+Sm+1)
      (xs.foldl (fun c x => g c x (v x)) (c₀ a)) := by
  have hr := foldWhile_runs (start := start) (nxt := nxt) (M := M)
    (g := g) (c₀ := c₀) ho (fun _ => T) v Sx Sc Sm hM hx hc
  apply hr.mono
  · rw [sum_constant]
    exact Nat.mul_le_mul_right _ hV
  · omega

/-- Combine the actual bounded run with the common envelope. A bound
on the retained frontier plus accumulator is separate from the bound on
the leaf state. -/
theorem envelope_foldWhile_runs {α β γ τ : Type} [HasSize τ] [HasSize γ]
    {start : α → Option τ} {nxt : τ → Option τ} {M : Stepped τ β}
    {g : γ → τ → β → γ} {c₀ : α → γ} {a : α} {xs : List τ}
    (ho : Orbit nxt (start a) xs) (v : τ → β) (V B Sx Sc : Nat)
    (hV : xs.length ≤ V)
    (hM : ∀ x ∈ xs, M.Runs x B B (v x))
    (hx : ∀ x ∈ xs, size x ≤ Sx)
    (hc : ∀ l, l <+: xs → size (l.foldl (fun c x => g c x (v x)) (c₀ a)) ≤ Sc)
    (K J d e m h z : Nat)
    (hv : V ≤ K*(m+2)^d*2^h)
    (hb : B ≤ J*(m+2)^e*2^z)
    (hs : Sx+Sc ≤ K*(m+2)^d*2^h) :
    let E := (K+1)*(J+1)*(m+2)^(d+e)*2^(h+z)
    (foldWhile start nxt M g c₀).Runs a E E
      (xs.foldl (fun c x => g c x (v x)) (c₀ a)) := by
  have hr := bounded_foldWhile_runs ho v V B Sx Sc B hV hM hx hc
  obtain ⟨ht,hs'⟩ := visit_envelope K J d e m h z V B (Sx+Sc) hv hb hs
  exact hr.mono ht hs'

#print axioms bounded_foldWhile_runs
#print axioms envelope_foldWhile_runs
end GIR.Complexity
