import GIR.Complexity.Geography.PolyTRetrievalCoefficient
import GIR.Complexity.Composition.PolyTWitnessDerived

/-! Data-valued ports of the existing certified operations. Original algorithm and resource proofs are retained. -/
namespace GIR.Complexity.PolyTRetrievalCoefficient
open Groundwork GIR.RobustRetrieval
open PolyTWitness

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def missStep_numbered :
    PolyTWitness (fun p : MissState × Bool => missStep p.1 p.2) := by
  unfold missStep
  numbered_fun

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def miss_numbered : PolyTWitness (fun p : Masks => miss p.1 p.2) := by
  let h : PolyTWitness (fun p : Masks => p.1.foldl missStep (p.2,0)) := by
    refine PolyTWitness.foldlAddBound (g := fun (_ : Masks) a b => missStep a b)
      (by numbered_fun) (by numbered_fun) ?_ ⟨fun _ => 3, PBWitness.const 3, ?_⟩
    · exact PolyTWitness.comp (g := fun p : Masks × MissState × Bool => p.2)
        missStep_numbered (by numbered_fun)
    · intro p a b _
      rcases a with ⟨t,n⟩
      have ht : len t.tail ≤ len t := by
        cases t <;> simp [len_bools]
      have hn : len (n + if b && !(t.headD true) then 1 else 0) ≤ len n + 3 := by
        apply PolyT.len_le_of_le_dbl
        split <;> omega
      change len (t.tail,n + if b && !(t.headD true) then 1 else 0) ≤ len (t,n)+3
      rw [len_pair, len_pair]
      omega
  exact (PolyTWitness.snd h).congr fun p => by rw [missFold_eq, Nat.zero_add]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def distance_numbered : PolyTWitness distance :=
  PolyTWitness.comp (g := fun p : Input => (p.1,p.2.1)) miss_numbered (by numbered_fun)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def top_numbered : PolyTWitness top := by
  unfold top
  exact PolyTWitness.sub distance_numbered (PolyTWitness.const 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def boundedStats_numbered :
    PolyTWitness (fun p : Input => statsRun (top p) (min p.2.2 p.1.length)) := by
  let hr : PolyTWitness (fun p : Input => List.range (min p.2.2 p.1.length)) :=
    PolyTWitness.range (PolyTWitness.unary_min_length (by numbered_fun) (by numbered_fun))
  let hn : PolyTWitness (fun p : Input × (Nat × Nat) × Nat => top p.1) :=
    PolyTWitness.comp (g := fun p : Input × (Nat × Nat) × Nat => p.1)
      top_numbered (by numbered_fun)
  let hstep : PolyTWitness (fun p : Input × (Nat × Nat) × Nat =>
      statsStep (top p.1) p.2.1 p.2.2) := by
    let h : PolyTWitness (fun p : Nat × (Nat × Nat) × Nat => statsStep p.1 p.2.1 p.2.2) := by
      unfold statsStep
      numbered_fun
    exact PolyTWitness.comp (g := fun p : Input × (Nat × Nat) × Nat => (top p.1,p.2))
      h (PolyTWitness.prodMk hn (by numbered_fun))
  let hf : PolyTWitness (fun p : Input =>
      (List.range (min p.2.2 p.1.length)).foldl (statsStep (top p)) (1,1)) := by
    refine PolyTWitness.foldlBound hr (PolyTWitness.const (1,1)) hstep
      ⟨fun n => 6*n+14, ((PBWitness.const 6).mul PBWitness.id').add (PBWitness.const 14), ?_⟩
    intro p k
    rw [List.take_range, statsFold_eq]
    have hb := statsRun_bounds (top p) (min k (min p.2.2 p.1.length))
    have he : statsRun (top p) (min k (min p.2.2 p.1.length)) =
        stats (top p) (min k (min p.2.2 p.1.length)) :=
      (statsRun_correct _ _).trans (stats_correct _ _).symm
    rw [he] at hb
    have hn : top p ≤ p.1.length := by
      unfold top distance
      have h := (GIR.Linear.miss_le_weight p.1 p.2.1).trans
        (GIR.Linear.weight_le_width p.1)
      omega
    have hs : Nat.size (2^(top p)) ≤ top p+1 := by
      rw [Nat.size_le, pow_succ]
      have h := Nat.two_pow_pos (top p)
      omega
    have h1 := (Nat.size_le_size hb.1).trans hs
    have h2 := (Nat.size_le_size hb.2).trans hs
    have hl : p.1.length ≤ len p := by
      rcases p with ⟨s,t,d⟩
      change s.length ≤ len (s,t,d)
      rw [len_pair s (t,d),len_bools]
      omega
    rw [← Prod.eta (stats (top p) (min k (min p.2.2 p.1.length))), len_pair, len_nat, len_nat]
    dsimp only
    omega
  exact hf.congr fun p => by
    rw [statsFold_eq, stats_correct, statsRun_correct]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def coefficient_numbered :
    PolyTWitness (fun p : Input => GIR.Linear.coefficient p.1 p.2.1 p.2.2) := by
  let hmag : PolyTWitness (fun p : Input =>
      ((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)) :=
    PolyTWitness.natCast (PolyTWitness.fst boundedStats_numbered)
  let hsign : PolyTWitness (fun p : Input =>
      GIR.Linear.tailSign p.2.2
        ((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)) := by
    let h : PolyTWitness (fun p : Nat × Int => GIR.Linear.tailSign p.1 p.2) := by
      unfold GIR.Linear.tailSign
      numbered_fun
    exact PolyTWitness.comp (g := fun p : Input =>
      (p.2.2,((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)))
      h (PolyTWitness.prodMk (by numbered_fun) hmag)
  let hg : PolyTWitness (fun p : Input => decide
      (p.1.length = p.2.1.length ∧ p.2.2 < distance p)) := by
    let hd : PolyTWitness (fun p : Input => decide (p.2.2 < distance p)) :=
      PolyTWitness.decide_lt (by numbered_fun) distance_numbered
    let hl : PolyTWitness (fun p : Input => decide (p.1.length = p.2.1.length)) := by numbered_fun
    exact (PolyTWitness.and' hl hd).congr fun p => by simp
  refine (PolyTWitness.cond' hg hsign (PolyTWitness.const (0 : Int))).congr fun p => ?_
  by_cases hl : p.1.length = p.2.1.length
  · by_cases hd : p.2.2 < distance p
    · have hm : p.2.2 ≤ p.1.length := by
        have h := (GIR.Linear.miss_le_weight p.1 p.2.1).trans (GIR.Linear.weight_le_width p.1)
        unfold distance at hd
        omega
      have hn : ¬ miss p.1 p.2.1 ≤ p.2.2 := by unfold distance at hd; omega
      have hd' : p.2.2 < miss p.1 p.2.1 := hd
      have hm' : p.2.2 ≤ p.2.1.length := hl ▸ hm
      simp [GIR.Linear.coefficient,GIR.Linear.distanceCoefficient,hl,hd',hn,top,distance,Nat.min_eq_left hm']
    · have hn : miss p.1 p.2.1 ≤ p.2.2 := by unfold distance at hd; omega
      simp [GIR.Linear.coefficient,GIR.Linear.distanceCoefficient,hl,hd,hn]
  · simp [GIR.Linear.coefficient,hl]

end GIR.Complexity.PolyTRetrievalCoefficient
