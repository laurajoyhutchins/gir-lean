import GIR.Complexity.Enumeration.EnumerationAccounting
import GIR.Complexity.Geography.EnumeratedAdviceBounds
import GIR.Geography.AdviceEnumeration
import GIR.Geography.OccupiedCodec
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

/-! The enumeration budget must hold for every legal advice vector,
including vectors not induced by any global assignment. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval GIR.Geography

private theorem domains_length_le (ds : List (List Int)) (K : Nat)
    (h : ∀ d ∈ ds, d.length ≤ K) :
    (ds.map List.length).prod ≤ K^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (K^ds.length) K]
    exact Nat.mul_le_mul hd ht

theorem hintDomains_card_bound (p : Prepared) (B : Nat)
    (h : ∀ b ∈ p.blocks, b.length ≤ B) :
    (hintDomains p |>.map List.length).prod ≤ (B+1)^(p.blocks.length*p.keys.length) := by
  have hh : ∀ dom ∈ hintDomains p, dom.length ≤ B+1 := by
    intro dom hd
    unfold hintDomains at hd
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    simp
    exact h b hb
  simpa [hintDomains_width] using domains_length_le (hintDomains p) (B+1) hh

/-- A uniform fixed-width bound on the number of advice visits, using
the same packet size as the recovered historical codec. -/
theorem hintDomains_packet_bound (p : Prepared)
    (h : ∀ b ∈ p.blocks, b.length ≤ 2^(2*p.placement.k)) :
    (hintDomains p |>.map List.length).prod ≤
      2^(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) := by
  have hb := hintDomains_card_bound p (2^(2*p.placement.k)) h
  have hp : 2^(2*p.placement.k)+1 ≤ 2^(packetWidth p.placement.k) := by
    unfold packetWidth
    rw [Nat.pow_succ]
    have hpos := Nat.two_pow_pos (2*p.placement.k)
    omega
  calc
    _ ≤ (2^(2*p.placement.k)+1)^(p.blocks.length*p.keys.length) := hb
    _ ≤ (2^(packetWidth p.placement.k))^(p.blocks.length*p.keys.length) :=
      Nat.pow_le_pow_left hp _
    _ = _ := by rw [← Nat.pow_mul]; congr 1; ac_rfl

theorem hintDomains_budget_bound (p : Prepared) (a b n : Nat)
    (hcap : ∀ block ∈ p.blocks, block.length ≤ 2^(2*p.placement.k))
    (hbudget : b*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) ≤ a*n)
    (hb : 0 < b) :
    (hintDomains p |>.map List.length).prod ≤ 2^(a*n/b) := by
  apply (hintDomains_packet_bound p hcap).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbudget)

#print axioms hintDomains_card_bound
#print axioms hintDomains_packet_bound
#print axioms hintDomains_budget_bound
end GIR.Complexity
