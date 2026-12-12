/-
Adapted from Anthropic formal-math ToTuring/Machine/Host.lean,
revision 6bb031d7ecd6f25331359cd20e5d4333f389da9b.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Changes: retain the typed terminal value in the existing loop proof
and certify a semantic completion marker. No change to machine code.
-/
import ToTuring.Machine.Host
import ToTuring.Closure.Cases

namespace Groundwork
open TM Turing Host

/-- Reuse the Boolean host loop for any encoded result type. Only its
completion marker is Boolean; the original result remains in the state. -/
abbrev terminalMarker {β : Type} (M : Stepped (List Bool) β) :
    Stepped (List Bool) Bool where
  σ := M.σ
  sz := M.sz
  init := M.init
  step := M.step
  out := fun s => (M.out s).elim none (fun _ => some true)

theorem terminalMarker_poly {β : Type} [Enc β]
    (M : Stepped (List Bool) β) [IsPolyT M] :
    PolyT (fun s : M.σ => (terminalMarker M).out s) := by
  change PolyT (fun s : M.σ => (M.out s).elim (none : Option Bool) (fun _ => some true))
  exact PolyT.optionElim (IsPolyT.out (M := M))
    (PolyT.const none) (PolyT.const (some true))

/-- The old host already leaves the terminal state on its main stack.
Strengthen that same execution proof to retain its exact typed output.
No new control program, port allocation or arithmetic instructions. -/
theorem terminalLoop_within {β : Type} (M : Stepped (List Bool) β)
    [Enc M.σ] {Ps Po : Fr} {tS tO : ℕ → ℕ}
    (hS : ∀ (s : M.σ) (M' A B N : List Sym),
      Ps.Within (st (wd s ++ M') A B N) (tS (len s))
        (st (wd (M.step s) ++ M') A B N))
    (hO : ∀ (s : M.σ) (M' A B N : List Sym),
      Po.Within (st (wd s ++ M') A B N) (tO (len s))
        (st (wd ((terminalMarker M).out s) ++ M') A B N))
    (mS : Monotone tS) (mO : Monotone tO) {S L : ℕ}
    (hL : ∀ s : M.σ, size s ≤ S → len s ≤ L) {b : β}
    {s : M.σ} {t : ℕ} (h : M.Reaches S b s t) :
    ∃ s' : M.σ, size s' ≤ S ∧ M.out s' = some b ∧
      Frag.Within (mainLoop Ps Po)
        (withIO [] (st (wd ((terminalMarker M).out s) ++ (wd s ++ [])) [] [] []))
        (t * (1 + (tS L + (3 * L + 3 + tO L))) + 1)
        (withIO [true] (st (wd s' ++ []) [] [] [])) := by
  induction h with
  | @halt s t ho hs =>
    refine ⟨s, hs, ho, 1, by omega, ?_⟩
    have hm : (terminalMarker M).out s = some true := by
      simp [terminalMarker, ho]
    rw [hm]
    exact Frag.loop_runs_exit (chkQ_some _ _ _ _ _ true)
  | @step s t ho hs hr ih =>
    obtain ⟨s', hs', hout, n, hn, hrun⟩ := ih
    have hlook := look_within (M := terminalMarker M) hO (M.step s) [] [] [] []
    obtain ⟨m, hm, hb⟩ := within_io ((hS s [] [] [] []).seq hlook) []
    refine ⟨s', hs', hout, 1 + m + n, ?_, ?_⟩
    · have h1 := mS (hL s hs)
      have hstep : size (M.step s) ≤ S := by
        cases hr with
        | halt _ hs => exact hs
        | step _ hs _ => exact hs
      have h2 := hL _ hstep
      have h3 := mO h2
      have e : (t + 1) * (1 + (tS L + (3 * L + 3 + tO L))) =
          t * (1 + (tS L + (3 * L + 3 + tO L))) +
            (1 + (tS L + (3 * L + 3 + tO L))) := Nat.succ_mul _ _
      have hm' : m ≤ tS (len s) + (3 * len (M.step s) + 3 + tO (len (M.step s))) := hm
      rw [e]
      omega
    · have hnone : (terminalMarker M).out s = none := by
        simp [terminalMarker, ho]
      rw [hnone]
      exact Frag.loop_runs_iter (chkQ_none _ _ _ _ _) hb hrun

#print axioms terminalMarker_poly
#print axioms terminalLoop_within
end Groundwork
