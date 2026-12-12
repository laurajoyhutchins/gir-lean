/-
Adapted from Anthropic formal-math ToTuring/Machine/Host.lean,
revision 6bb031d7ecd6f25331359cd20e5d4333f389da9b.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Changes: reuse the host with a completion marker, append the certified
result reader, and designate the existing main stack as output.
-/
import GIRHostTerminal
import GIRHostSize

namespace Groundwork
open TM Turing Host

namespace ResultHost

/-- Clear the one-bit completion marker; the actual result uses the
already supported finite alphabet Sym, with no bit serialization loop. -/
def clearMarker : FrIO := Frag.ofStmt (.pop none (fun _ _ => none) .halt)

theorem clearMarker_within (w : List Sym) :
    clearMarker.Within (withIO [true] (st w [] [] [])) 1
      (withIO [] (st w [] [] [])) :=
  ⟨1, le_rfl, Frag.ofStmt_runs (by simp [TM2.stepAux, clearMarker])⟩

def prog (Pi Ps Po Pr : Fr) : FrIO :=
  (((prologue.seq (Pi.seq (look Po)).io).seq (mainLoop Ps Po)).seq
    Pr.io).seq clearMarker

/-- Same machine, with its existing work stack as the output stack. -/
abbrev tmOf (H : FrIO) : FinTM2 :=
  { Host.tmOf H with k₁ := some .main }

theorem haltList_tmOf (H : FrIO) (y : List Sym) :
    @Eq (TM2.Cfg Γio H.Λ (Option Sym)) (haltList (tmOf H) y)
      ⟨none, none, withIO [] (st y [] [] [])⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

theorem outputs {H : FrIO} {x : List Bool} {y : List Sym} {t : ℕ}
    (h : H.Within (withIO x (st [] [] [] [])) t
      (withIO [] (st y [] [] []))) {x' : List Bool} {y' : List Sym}
    (hx : x' = x) (hy : y' = y) :
    Nonempty (TM2OutputsInTime (tmOf H) x' (some y') t) := by
  subst x' y'
  obtain ⟨n, hn, hr⟩ := h
  refine ⟨⟨⟨n, ?_⟩, hn⟩⟩
  have e := hr.iterate
  have hi : initList (tmOf H) x = ⟨some H.entry, none, withIO x (st [] [] [] [])⟩ :=
    Host.initList_tmOf H x
  rw [hi, show Option.map (haltList (tmOf H)) (some y) = some (haltList (tmOf H) y) from rfl, haltList_tmOf H y]
  exact e

end ResultHost

/-- Expose the existing result host fragment and its output-length bound, so
canonical output decoding can be composed with the same verified run. -/
theorem exists_frag_result {β : Type} [Enc β]
    (M : Stepped (List Bool) β) [IsPolyT M] :
    ∃ (P : Host.FrIO) (c : ℕ),
      ∀ (x : List Bool) (T S : ℕ) (b : β), M.Runs x T S b →
        P.Within (withIO x (st [] [] [] [])) (c * (T + 1) * (x.length + S + 1) ^ c)
          (withIO [] (st (wd (some b)) [] [] [])) ∧
        (wd (some b)).length ≤ c * (T + 1) * (x.length + S + 1) ^ c := by
  obtain ⟨Pi, tI, pI, mI, hI, -⟩ := (IsPolyT.init (M := M)).elim
  obtain ⟨Ps, tS, pS, mS, hS, -⟩ := (IsPolyT.step (M := M)).elim
  obtain ⟨Po, tO, pO, mO, hO, -⟩ := (terminalMarker_poly M).elim
  obtain ⟨Pr, tR, pR, mR, hR, hlenR⟩ := (IsPolyT.out (M := M)).elim
  let L : ℕ → ℕ := fun n => 7 * (n + 2)
  let K : ℕ → ℕ := fun n => 3 * L n + 3 + tO (L n)
  let G : ℕ → ℕ := fun n => 1 + (tS (L n) + K n)
  let Q : ℕ → ℕ := fun n => 4*n+3 + (tI (3*n+2) + K n) + 1 +
    tR (L n) + 1 + G n
  have pL : PB L := (PB.const 7).mul (PB.id'.add (PB.const 2))
  have pK : PB K := (((PB.const 3).mul pL).add (PB.const 3)).add (pO.comp pL)
  have pG : PB G := (PB.const 1).add ((pS.comp pL).add pK)
  have pQ : PB Q :=
    let pA := (((PB.const 4).mul PB.id').add (PB.const 3)).add
      ((pI.comp (((PB.const 3).mul PB.id').add (PB.const 2))).add pK)
    (((pA.add (PB.const 1)).add (pR.comp pL)).add (PB.const 1)).add pG
  obtain ⟨c,hc⟩ := pQ
  refine ⟨ResultHost.prog Pi Ps Po Pr, c, fun x T S b hr => ?_⟩
  · let n := x.length + S
    have hL : ∀ s : M.σ, size s ≤ S → len s ≤ L n := by
      intro s hs
      have h := Carried.le s
      dsimp [L,n]
      omega
    obtain ⟨s',hs',hout,hloop⟩ :=
      terminalLoop_within M hS hO mS mO hL hr
    letI : Enc (terminalMarker M).σ := IsPolyT.enc (M := M)
    have h1 := prologue_within x
    have h2 := within_io ((hI x [] [] [] []).seq
      (look_within (M := terminalMarker M) hO (M.init x) [] [] [] [])) []
    simp only [List.append_nil] at h2
    have h3 := within_io (hR s' [] [] [] []) [true]
    rw [hout] at h3
    simp only [List.append_nil] at h3 hloop
    change Frag.Within (mainLoop Ps Po)
      (withIO [] (st (wd ((terminalMarker M).out (M.init x)) ++ wd (M.init x)) [] [] []))
      (T * (1 + (tS (L n) + (3 * L n + 3 + tO (L n)))) + 1)
      (withIO [true] (st (wd s') [] [] [])) at hloop
    have h4 := ResultHost.clearMarker_within (wd (some b))
    have h := (((h1.seq h2).seq hloop).seq h3).seq h4
    have hi : size (M.init x) ≤ S := by
      cases hr with
      | halt _ hs => exact hs
      | step _ hs _ => exact hs
    have hinit := hL _ hi
    have hfin := hL s' hs'
    have gi := mI (show len x ≤ 3*n+2 by rw [len_bools]; dsimp [n]; omega)
    have go := mO hinit
    have gr := mR hfin
    have hq := hc n
    change Q n ≤ c*(n+1)^c at hq
    have hG : G n ≤ c*(n+1)^c := by
      dsimp [Q] at hq
      omega
    have hm := Nat.mul_le_mul_left T hG
    have he : c*(T+1)*(n+1)^c = T*(c*(n+1)^c)+c*(n+1)^c := by ring
    change (ResultHost.prog Pi Ps Po Pr).Within _ (c*(T+1)*(n+1)^c) _ ∧
      (wd (some b)).length ≤ c*(T+1)*(n+1)^c
    refine ⟨h.mono ?_, ?_⟩
    · rw [he]
      dsimp [Q] at hq
      dsimp [G,K] at hG hm hq
      have hlen := len_bools x
      have hinit' := hL (M.init x) hi
      dsimp [n, L] at *
      omega
    · have hs := hlenR s'
      rw [hout] at hs
      have hz : (wd (some b)).length ≤ tR (L n) := hs.trans gr
      have hq' : tR (L n) ≤ c*(n+1)^c := by dsimp [Q] at hq; omega
      rw [he]
      exact (hz.trans hq').trans (Nat.le_add_left _ _)

/-- The original public finite-alphabet result, obtained from the same fragment. -/
theorem exists_tm_result {β : Type} [Enc β]
    (M : Stepped (List Bool) β) [IsPolyT M] :
    ∃ (N : TM2ComputableAux Bool Sym) (c : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x : List Bool) (T S : ℕ) (b : β), M.Runs x T S b →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some ((wd (some b)).map N.outputAlphabet.invFun))
          (c * (T + 1) * (x.length + S + 1) ^ c)) := by
  obtain ⟨P,c,hr⟩ := exists_frag_result M
  refine ⟨⟨ResultHost.tmOf P, Equiv.refl _, Equiv.refl _⟩, c, ?_, ?_⟩
  · intro k; cases k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · intro x T S b h
    exact ResultHost.outputs (hr x T S b h).1 (List.map_id x) (List.map_id (wd (some b)))

#print axioms exists_frag_result
#print axioms exists_tm_result
end Groundwork
