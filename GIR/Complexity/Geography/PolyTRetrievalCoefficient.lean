import GIR.RobustRetrieval.Coefficient
import ToTuring.Lib.Int
import ToTuring.Lib.Unary

/-! Certify the canonical closed-form retrieval coefficient, not the
inclusion-exclusion reference recurrence. The binomial loop is bounded
by the actual mask length, even for an arbitrary binary cutoff. -/
namespace GIR.Complexity.PolyTRetrievalCoefficient
open Groundwork GIR.RobustRetrieval

abbrev Masks := Mask × Mask
abbrev MissState := Mask × Nat

def missStep (a : MissState) (b : Bool) : MissState :=
  (a.1.tail, a.2 + if b && !(a.1.headD true) then 1 else 0)

theorem missStep_poly :
    PolyT (fun p : MissState × Bool => missStep p.1 p.2) := by
  unfold missStep
  fun_prop

theorem missFold_eq (s t : Mask) (a : Nat) :
    (s.foldl missStep (t,a)).2 = a + miss s t := by
  induction s generalizing t a with
  | nil => cases t <;> simp [miss]
  | cons b s ih =>
    cases t with
    | nil =>
      simp only [List.foldl_cons, missStep, List.tail_nil, List.headD_nil,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [ih]
      cases s <;> simp [miss]
    | cons c t =>
      simp only [List.foldl_cons, missStep, List.tail_cons, List.headD_cons]
      rw [ih]
      cases b <;> cases c <;> simp [miss] <;> omega

theorem miss_poly : PolyT (fun p : Masks => miss p.1 p.2) := by
  have h : PolyT (fun p : Masks => p.1.foldl missStep (p.2,0)) := by
    refine PolyT.foldl_add (g := fun (_ : Masks) a b => missStep a b)
      (by fun_prop) (by fun_prop) ?_ ⟨fun _ => 3, PB.const 3, ?_⟩
    · exact PolyT.comp (g := fun p : Masks × MissState × Bool => p.2)
        missStep_poly (by fun_prop)
    · intro p a b _
      rcases a with ⟨t,n⟩
      have ht : len t.tail ≤ len t := by
        cases t <;> simp [len_bools] <;> omega
      have hn : len (n + if b && !(t.headD true) then 1 else 0) ≤ len n + 3 := by
        apply PolyT.len_le_of_le_dbl
        split <;> omega
      change len (t.tail,n + if b && !(t.headD true) then 1 else 0) ≤ len (t,n)+3
      rw [len_pair, len_pair]
      omega
  exact (PolyT.snd h).congr fun p => by rw [missFold_eq, Nat.zero_add]

abbrev Input := Mask × Mask × Nat

def distance (p : Input) : Nat := miss p.1 p.2.1
def top (p : Input) : Nat := distance p - 1

def statsStep (n : Nat) (a : Nat × Nat) (j : Nat) : Nat × Nat :=
  let next := a.1 * (n-j) / (j+1)
  (next,a.2+next)

theorem statsFold_eq (n j : Nat) :
    (List.range j).foldl (statsStep n) (1,1) = stats n j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem distance_poly : PolyT distance :=
  PolyT.comp (g := fun p : Input => (p.1,p.2.1)) miss_poly (by fun_prop)

theorem top_poly : PolyT top := by
  unfold top
  exact PolyT.sub distance_poly (PolyT.const 1)

/-- Only the requested coefficient is needed, but the original
consecutive coefficient/sum state is reused unchanged. -/
theorem boundedStats_poly :
    PolyT (fun p : Input => statsRun (top p) (min p.2.2 p.1.length)) := by
  have hr : PolyT (fun p : Input => List.range (min p.2.2 p.1.length)) :=
    PolyT.range (PolyT.unary_min_length (by fun_prop) (by fun_prop))
  have hn : PolyT (fun p : Input × (Nat × Nat) × Nat => top p.1) :=
    PolyT.comp (g := fun p : Input × (Nat × Nat) × Nat => p.1)
      top_poly (by fun_prop)
  have hstep : PolyT (fun p : Input × (Nat × Nat) × Nat =>
      statsStep (top p.1) p.2.1 p.2.2) := by
    have h : PolyT (fun p : Nat × (Nat × Nat) × Nat => statsStep p.1 p.2.1 p.2.2) := by
      let T := Nat × (Nat × Nat) × Nat
      have next : PolyT (fun p : T => p.2.1.1 * (p.1-p.2.2) / (p.2.2+1)) :=
        PolyT.div
          (PolyT.mul (PolyT.fst (PolyT.fst (PolyT.snd PolyT.id')))
            (PolyT.sub (PolyT.fst PolyT.id') (PolyT.snd (PolyT.snd PolyT.id'))))
          (PolyT.add (PolyT.snd (PolyT.snd PolyT.id')) (PolyT.const 1))
      exact PolyT.prodMk next (PolyT.add (PolyT.snd (PolyT.fst (PolyT.snd PolyT.id'))) next)
    exact PolyT.comp (g := fun p : Input × (Nat × Nat) × Nat => (top p.1,p.2))
      h (PolyT.prodMk hn (by fun_prop))
  have hf : PolyT (fun p : Input =>
      (List.range (min p.2.2 p.1.length)).foldl (statsStep (top p)) (1,1)) := by
    refine PolyT.foldl hr (PolyT.const (1,1)) hstep
      ⟨fun n => 6*n+14, ((PB.const 6).mul PB.id').add (PB.const 14), ?_⟩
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

theorem coefficient_poly :
    PolyT (fun p : Input => GIR.Linear.coefficient p.1 p.2.1 p.2.2) := by
  have hmag : PolyT (fun p : Input =>
      ((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)) :=
    PolyT.natCast (PolyT.fst boundedStats_poly)
  have hsign : PolyT (fun p : Input =>
      GIR.Linear.tailSign p.2.2
        ((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)) := by
    have h : PolyT (fun p : Nat × Int => GIR.Linear.tailSign p.1 p.2) := by
      unfold GIR.Linear.tailSign
      fun_prop
    exact PolyT.comp (g := fun p : Input =>
      (p.2.2,((statsRun (top p) (min p.2.2 p.1.length)).1 : Int)))
      h (PolyT.prodMk (by fun_prop) hmag)
  have hg : PolyT (fun p : Input => decide
      (p.1.length = p.2.1.length ∧ p.2.2 < distance p)) := by
    have hd : PolyT (fun p : Input => decide (p.2.2 < distance p)) :=
      PolyT.decide_lt (by fun_prop) distance_poly
    have hl : PolyT (fun p : Input => decide (p.1.length = p.2.1.length)) := by fun_prop
    exact (PolyT.and' hl hd).congr fun p => by simp
  refine (PolyT.cond' hg hsign (PolyT.const (0 : Int))).congr fun p => ?_
  by_cases hl : p.1.length = p.2.1.length
  · by_cases hd : p.2.2 < distance p
    · have hm : p.2.2 ≤ p.1.length := by
        have h := (GIR.Linear.miss_le_weight p.1 p.2.1).trans (GIR.Linear.weight_le_width p.1)
        unfold distance at hd
        omega
      have hn : ¬ miss p.1 p.2.1 ≤ p.2.2 := by unfold distance at hd; omega
      have hd' : p.2.2 < miss p.1 p.2.1 := hd
      have hm' : p.2.2 ≤ p.2.1.length := hl ▸ hm
      simp [GIR.Linear.coefficient,GIR.Linear.distanceCoefficient,hl,hd',hn,top,distance,Nat.min_eq_left hm,Nat.min_eq_left hm']
    · have hn : miss p.1 p.2.1 ≤ p.2.2 := by unfold distance at hd; omega
      simp [GIR.Linear.coefficient,GIR.Linear.distanceCoefficient,hl,hd,hn]
  · simp [GIR.Linear.coefficient,hl]

#print axioms miss_poly
#print axioms boundedStats_poly
#print axioms coefficient_poly
end GIR.Complexity.PolyTRetrievalCoefficient
