/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Adapted from ToTuring/Machine/Host.lean, upstream revision
6bb031d7ecd6f25331359cd20e5d4333f389da9b.
Changes: independent reachable state-size bound, initialization monotonicity.
Original source and its blob provenance remain unchanged.
-/
import ToTuring.Machine.Host

/-! The same host machine with a polynomial in input length and actual
reachable state size. Boolean output retained; no uniform counting claim. -/
namespace Groundwork
open TM Turing Host

theorem exists_tm_size (M : Stepped (List Bool) Bool) [IsPolyT M] :
    ∃ (N : TM2ComputableAux Bool Bool) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x : List Bool) (T S : ℕ) (b : Bool), M.Runs x T S b →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun) (some ([b].map N.outputAlphabet.invFun))
          (c * (T + 1) * (x.length + S + 1) ^ c)) := by
  obtain ⟨Pi, tI, pI, mI, hI, -⟩ := (IsPolyT.init (M := M)).elim
  obtain ⟨Ps, tS, pS, mS, hS, -⟩ := (IsPolyT.step (M := M)).elim
  obtain ⟨Po, tO, pO, mO, hO, -⟩ := (IsPolyT.out (M := M)).elim
  have pL : PB fun n => 7 * (n + 2) := (PB.const 7).mul (PB.id'.add (PB.const 2))
  have pK : PB fun n => 3 * (7 * (n + 2)) + 3 + tO (7 * (n + 2)) :=
    (((PB.const 3).mul pL).add (PB.const 3)).add (pO.comp pL)
  have pG : PB fun n => 1 + (tS (7 * (n + 2)) + (3 * (7 * (n + 2)) + 3 + tO (7 * (n + 2)))) :=
    (PB.const 1).add ((pS.comp pL).add pK)
  have pQ : PB fun n => (4 * n + 3 + (tI (3 * n + 2) + (3 * (7 * (n + 2)) + 3 + tO (7 * (n + 2)))) + 1 +
      (7 * (n + 2) + 1)) + (1 + (tS (7 * (n + 2)) + (3 * (7 * (n + 2)) + 3 + tO (7 * (n + 2))))) :=
    ((((((PB.const 4).mul PB.id').add (PB.const 3)).add
      ((pI.comp (((PB.const 3).mul PB.id').add (PB.const 2))).add pK)).add (PB.const 1)).add
      (pL.add (PB.const 1))).add pG
  obtain ⟨c, hc⟩ := pQ
  refine ⟨⟨tmOf (prog Pi Ps Po), Equiv.refl _, Equiv.refl _⟩, c, fun k => ?_, fun x T S b hr => ?_⟩
  · rcases k with _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · obtain ⟨L, hLdef⟩ : ∃ L, L = 7 * (x.length + S + 2) := ⟨_, rfl⟩
    have hL : ∀ s : M.σ, size s ≤ S → len s ≤ L := fun s hs => by
      have h1 := Carried.le s
      have h2 := hs
      omega
    obtain ⟨s', hs', h3⟩ := mainLoop_within hS hO mS mO hL hr
    have h1 := prologue_within x
    have h2 := within_io ((hI x [] [] [] []).seq (look_within hO (M.init x) [] [] [] [])) []
    have h4 := within_io (dropF_within (Enc.toV s') [] [] [] []) [b]
    rw [List.append_nil] at h2
    have h := ((h1.seq h2).seq h3).seq h4
    have hc' := hc (x.length + S)
    dsimp only at hc'
    rw [← hLdef] at hc'
    refine outputs_of_within (h.mono ?_) (List.map_id x) (List.map_id [b])
    have g1 := hL _ (size_le_of_reaches hr)
    have g2 := mO g1
    have g3 : (code (Enc.toV s')).length ≤ L := hL s' hs'
    have g4 : len x = 3 * x.length + 2 := len_bools x
    rw [g4]
    have gI := mI (show 3 * x.length + 2 ≤ 3 * (x.length + S) + 2 by omega)
    obtain ⟨G, hG⟩ : ∃ G, G = 1 + (tS L + (3 * L + 3 + tO L)) := ⟨_, rfl⟩
    rw [← hG] at hc' ⊢
    obtain ⟨Y, hY⟩ : ∃ Y, Y = c * (x.length + S + 1) ^ c := ⟨_, rfl⟩
    have e : c * (T + 1) * (x.length + S + 1) ^ c = T * Y + Y := by rw [hY]; ring
    rw [e]
    rw [← hY] at hc'
    have g5 : T * G ≤ T * Y := Nat.mul_le_mul_left _ (by omega)
    omega


#print axioms exists_tm_size
end Groundwork
