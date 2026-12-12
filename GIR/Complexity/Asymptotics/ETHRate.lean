import GIR.Complexity.Composition.PolyTUniformHost
import ThreeSatStatement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Reuse the exact upstream ETH infimum bridge and polynomial absorption
lemmas (Anthropic formal-math 6bb031d7ecd6f25331359cd20e5d4333f389da9b,
ToTuring/EndLemmas.lean and Wrap/Arith.lean). -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/




/-! From «`InTimeTM δ` for every δ > 0» (3-SAT in time O(2^{δn}) on Turing machines) to ¬ ETH_TM and
back (`not_ETH_TM_iff`):
the set of δ with `InTimeTM δ` is upward closed (`InTimeTM.mono`), so its infimum is 0 exactly if it
contains every δ > 0. -/

namespace Sat3

open Turing
open scoped NNReal ENNReal

/-- A machine that decides within t decides within any larger bound. -/
theorem DecidesTM.mono {M : TM2ComputableAux Bool Bool} {t t' : ℕ → ℕ} (h : DecidesTM M t)
    (ht : ∀ n, t n ≤ t' n) : DecidesTM M t' := by
  intro n φ hφ
  obtain ⟨b, hb, ⟨ev⟩⟩ := h n φ hφ
  exact ⟨b, hb, ⟨⟨ev.toEvalsTo, ev.steps_le_m.trans (ht n)⟩⟩⟩

/-- More time is allowed for a larger δ. -/
theorem InTimeTM.mono {δ δ' : ℝ≥0} (h : InTimeTM δ) (hδ : δ ≤ δ') : InTimeTM δ' := by
  obtain ⟨M, c, hfin, hM⟩ := h
  refine ⟨M, c, hfin, hM.mono fun n => Nat.floor_le_floor ?_⟩
  have : (2 : ℝ) ^ ((δ : ℝ) * n) ≤ (2 : ℝ) ^ ((δ' : ℝ) * n) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n))
  exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg c)

/-- The negation of ETH_TM is «on Turing machines 3-SAT is in time O(2^{δn}) for every δ > 0». -/
theorem not_ETH_TM_iff : ¬ETH_TM ↔ ∀ δ : ℝ≥0, 0 < δ → InTimeTM δ := by
  refine ⟨fun h δ hδ => ?_, fun h hpos => ?_⟩
  · have hlt : s₃TM < δ := (not_lt.1 h).trans_lt (ENNReal.coe_pos.2 hδ)
    simp only [s₃TM, iInf_lt_iff] at hlt
    obtain ⟨δ₀, h₀, hlt⟩ := hlt
    exact h₀.mono (ENNReal.coe_le_coe.1 hlt.le)
  · obtain ⟨r, hr₀, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
    exact (show s₃TM ≤ r from iInf₂_le r (h r (ENNReal.coe_pos.1 hr₀))).not_gt hr

end Sat3

namespace GIR.Complexity.ETHRate
theorem half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]
theorem le_two_mul_two_rpow {s : ℝ} (hs : 0 ≤ s) : s ≤ 2 * (2 : ℝ) ^ s := by
  have h2 := half_lt_log_two
  have h1 : s * Real.log 2 + 1 ≤ Real.exp (s * Real.log 2) := Real.add_one_le_exp _
  have e : (2 : ℝ) ^ s = Real.exp (s * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
  rw [e]
  nlinarith

/-- For every D and ε > 0 there is a c with (n+2)^D ≤ c·2^{εn} for all n. With K = D + 1: n + 2 ≤
(2K/ε + 2)·2^{εn/K}, and the K-th power of the right side is (2K/ε + 2)^K·2^{εn}. -/
theorem poly_below (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ c : ℕ, ∀ n : ℕ, ((n : ℝ) + 2) ^ D ≤ (c : ℝ) * (2 : ℝ) ^ (ε * n) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (D : ℝ) + 1 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨c, hc⟩ := exists_nat_ge ((2 * K / ε + 2) ^ (D + 1))
  refine ⟨c, fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : 0 ≤ ε * n / K := by positivity
  have h1 := le_two_mul_two_rpow hs
  have hp1 : 1 ≤ (2 : ℝ) ^ (ε * n / K) := Real.one_le_rpow one_le_two hs
  have h2 : (n : ℝ) + 2 ≤ (2 * K / ε + 2) * (2 : ℝ) ^ (ε * n / K) := by
    have e1 : (n : ℝ) = (K / ε) * (ε * n / K) := by field_simp
    have h3 : (K / ε) * (ε * n / K) ≤ (K / ε) * (2 * (2 : ℝ) ^ (ε * n / K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e2 : (2 * K / ε + 2) * (2 : ℝ) ^ (ε * n / K) = (K / ε) * (2 * (2 : ℝ) ^ (ε * n / K)) + 2 * (2 : ℝ) ^ (ε * n / K) := by ring
    rw [e2]
    linarith
  calc ((n : ℝ) + 2) ^ D ≤ ((n : ℝ) + 2) ^ (D + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ D)
    _ ≤ ((2 * K / ε + 2) * (2 : ℝ) ^ (ε * n / K)) ^ (D + 1) := pow_le_pow_left₀ (by positivity) h2 _
    _ = (2 * K / ε + 2) ^ (D + 1) * (2 : ℝ) ^ (ε * n) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (ε * n / K)), ← Real.rpow_mul zero_le_two]
        congr 2
        push_cast
        rw [← hK]
        field_simp
    _ ≤ (c : ℝ) * (2 : ℝ) ^ (ε * n) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg zero_le_two _)
open GIR.Complexity.PolyTUniformHost
private theorem member_le_sum (xs : List Nat) (x : Nat) (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hy
    · omega
    · have := ih hy
      omega

theorem sublinear_real_bound (K d : Nat) (H : Nat → Nat)
    (hH : SublinearExponent H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Nat, ∀ n : Nat, K*(n+2)^d*2^(H n) ≤
      ⌊(A : ℝ) * (2 : ℝ) ^ (δ * n)⌋₊ := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2 / δ)
  have hq' : (2 : ℝ) < (q : ℝ) * δ := by
    have h := (div_lt_iff₀ hδ).mp hq
    simpa [mul_comm] using h
  obtain ⟨N,hN⟩ := hH q
  let B := ((List.range N).map H).sum
  have hb (n : Nat) : (H n : ℝ) ≤ (B : ℝ) + δ/2*n := by
    by_cases hn : N ≤ n
    · have h : (q : ℝ) * (H n : ℝ) ≤ n := by exact_mod_cast hN n hn
      have hmul := mul_le_mul_of_nonneg_right hq'.le (show 0 ≤ (H n : ℝ) by positivity)
      have hmul' := mul_le_mul_of_nonneg_left h hδ.le
      nlinarith [show 0 ≤ (B : ℝ) by positivity]
    · have hmem : H n ∈ (List.range N).map H :=
        List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩
      have hsum : H n ≤ B := by
        exact member_le_sum _ _ hmem
      have hsum' : (H n : ℝ) ≤ B := by exact_mod_cast hsum
      linarith [show 0 ≤ δ/2*(n : ℝ) by positivity]
  obtain ⟨c,hc⟩ := poly_below d (show 0 < δ/2 by positivity)
  refine ⟨K*c*2^B,fun n => Nat.le_floor ?_⟩
  have hpow : (2 : ℝ) ^ (H n : ℝ) ≤ (2 : ℝ) ^ (B : ℝ) * (2 : ℝ) ^ (δ/2*n) := by
    rw [← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (hb n)
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) (H n), ← Real.rpow_natCast (2 : ℝ) B]
  calc (K : ℝ)*((n : ℝ)+2)^d*(2 : ℝ)^(H n : ℝ)
    ≤ (K : ℝ)*((c : ℝ)*(2 : ℝ)^(δ/2*n))*((2 : ℝ)^(B : ℝ)*(2 : ℝ)^(δ/2*n)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hc n) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = (K : ℝ)*c*(2 : ℝ)^(B : ℝ)*(2 : ℝ)^(δ*n) := by
      rw [show δ*n = δ/2*n+δ/2*n by ring, Real.rpow_add two_pos]
      ring
end GIR.Complexity.ETHRate
