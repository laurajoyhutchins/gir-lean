import StepMachines.Prog.Stepped
import GIR.Complexity.Asymptotics.VisitEnvelope

/-! Reuse the existing typed foldWhile machine. The list of frontier
visits is a proof witness, not an input to the executable machine. -/
namespace GIR.Complexity
open Groundwork Groundwork.Stepped

/-- Transport a running phase into an existing machine and charge the
single transition into its continuation. The embedding is proof-only. -/
theorem phase_reaches {α β γ δ : Type} {M : Stepped α β} {N : Stepped γ δ}
    (embed : M.σ → N.σ) {s : M.σ} {b : β} {c : δ} {T S U B : Nat}
    (h : M.Reaches S b s T)
    (hout : ∀ z, N.out (embed z) = none)
    (hsize : ∀ z, size z ≤ S → size (embed z) ≤ B)
    (hstep : ∀ z, M.out z = none → N.step (embed z) = embed (M.step z))
    (hfinish : ∀ z, M.out z = some b → N.Reaches B c (N.step (embed z)) U) :
    N.Reaches B c (embed s) (T+1+U) := by
  induction h with
  | @halt z t ho hs =>
    exact (Stepped.Reaches.step (hout z) (hsize z hs) (hfinish z ho)).mono (by omega) le_rfl
  | @step z t ho hs _ ih =>
    have hr : N.Reaches B c (N.step (embed z)) (t+1+U) := by
      rw [hstep z ho]
      exact ih
    exact (Stepped.Reaches.step (hout z) (hsize z hs) hr).mono (by omega) le_rfl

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
  · rw [List.map_const', List.sum_replicate]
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

/-- Lift a resource relation through any finite sequence of compositional
operations. Local certificates, not manually expanded aggregate formulas,
determine the resulting bound. -/
theorem fold_resource_bound {α β γ : Type}
    (f : β → α → β) (g : γ → α → γ) (R : β → γ → Prop)
    (ks : List α) (b : β) (N : γ) (hb : R b N)
    (hstep : ∀ k ∈ ks, ∀ b N, R b N → R (f b k) (g N k)) :
    R (ks.foldl f b) (ks.foldl g N) := by
  induction ks generalizing b N with
  | nil => exact hb
  | cons k ks ih =>
    exact ih (f b k) (g N k) (hstep k (by simp) b N hb)
      (fun j hj => hstep j (List.mem_cons_of_mem k hj))

#print axioms fold_resource_bound
#print axioms phase_reaches
#print axioms bounded_foldWhile_runs
#print axioms envelope_foldWhile_runs
end GIR.Complexity
