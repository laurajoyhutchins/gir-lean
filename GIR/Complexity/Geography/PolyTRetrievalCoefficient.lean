import GIR.RobustRetrieval.Coefficient
import GIR.Complexity.Composition.PolyTWitnessDerived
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def missStep_numbered :
    PolyTWitness (fun p : MissState × Bool => missStep p.1 p.2) := by
  unfold missStep
  numbered_fun

theorem missStep_poly :
    PolyT (fun p : MissState × Bool => missStep p.1 p.2) := missStep_numbered.toPolyT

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
      cases b <;> cases c <;> simp [miss]
      omega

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

theorem miss_poly : PolyT (fun p : Masks => miss p.1 p.2) := miss_numbered.toPolyT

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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def distance_numbered : PolyTWitness distance :=
  PolyTWitness.comp (g := fun p : Input => (p.1,p.2.1)) miss_numbered (by numbered_fun)

theorem distance_poly : PolyT distance := distance_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
def top_numbered : PolyTWitness top := by
  unfold top
  exact PolyTWitness.sub distance_numbered (PolyTWitness.const 1)

theorem top_poly : PolyT top := top_numbered.toPolyT

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- The consecutive-binomial fold is polynomial when its iteration count is
unary and the numerical top is bounded by the encoded input length. -/
def statsRun_witness {α : Type} [Enc α] {n j : α → Nat}
    (hn : PolyTWitness n) (hj : PolyTWitness.UnaryWitness j) (hsize : ∀ x, n x ≤ len x) :
    PolyTWitness (fun x => statsRun (n x) (j x)) := by
  let hstep : PolyTWitness (fun p : Nat × (Nat × Nat) × Nat => statsStep p.1 p.2.1 p.2.2) := by
    let T := Nat × (Nat × Nat) × Nat
    let next : PolyTWitness (fun p : T => p.2.1.1 * (p.1-p.2.2) / (p.2.2+1)) :=
      PolyTWitness.div
        (PolyTWitness.mul (PolyTWitness.fst (PolyTWitness.fst (PolyTWitness.snd PolyTWitness.id')))
          (PolyTWitness.sub (PolyTWitness.fst PolyTWitness.id') (PolyTWitness.snd (PolyTWitness.snd PolyTWitness.id'))))
        (PolyTWitness.add (PolyTWitness.snd (PolyTWitness.snd PolyTWitness.id')) (PolyTWitness.const 1))
    exact PolyTWitness.prodMk next (PolyTWitness.add (PolyTWitness.snd (PolyTWitness.fst (PolyTWitness.snd PolyTWitness.id'))) next)
  let hs : PolyTWitness (fun p : α × (Nat × Nat) × Nat => statsStep (n p.1) p.2.1 p.2.2) :=
    PolyTWitness.comp (g := fun p : α × (Nat × Nat) × Nat => (n p.1,p.2)) hstep
      (PolyTWitness.prodMk (PolyTWitness.comp hn PolyTWitness.id'.fst) PolyTWitness.id'.snd)
  let hf : PolyTWitness (fun x => (List.range (j x)).foldl (statsStep (n x)) (1,1)) := by
    refine PolyTWitness.foldlBound (g := fun x a k => statsStep (n x) a k) (PolyTWitness.range hj) (PolyTWitness.const (1,1)) hs
      ⟨fun k => 6*k+14, ((PBWitness.const 6).mul PBWitness.id').add (PBWitness.const 14), ?_⟩
    intro x k
    rw [List.take_range, statsFold_eq, stats_correct, ← statsRun_correct]
    have hb := statsRun_bounds (n x) (min k (j x))
    have hbits : Nat.size (2^(n x)) ≤ n x+1 := by
      rw [Nat.size_le, pow_succ]
      have h := Nat.two_pow_pos (n x)
      omega
    have h1 := (Nat.size_le_size hb.1).trans hbits
    have h2 := (Nat.size_le_size hb.2).trans hbits
    rw [← Prod.eta (statsRun (n x) (min k (j x))), len_pair, len_nat, len_nat]
    have := hsize x
    dsimp only
    omega
  exact hf.congr fun x => by rw [statsFold_eq, stats_correct, statsRun_correct]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
/-- Only the requested coefficient is needed, but the original
consecutive coefficient/sum state is reused unchanged. -/
def boundedStats_numbered :
    PolyTWitness (fun p : Input => statsRun (top p) (min p.2.2 p.1.length)) := by
  apply statsRun_witness top_numbered (PolyTWitness.unary_min_length (by numbered_fun) (by numbered_fun))
  intro p
  have h := (GIR.Linear.miss_le_weight p.1 p.2.1).trans
    (GIR.Linear.weight_le_width p.1)
  have hn : top p ≤ p.1.length := by unfold top distance; omega
  rcases p with ⟨s,t,d⟩
  rw [len_pair s (t,d),len_bools]
  exact hn.trans (by dsimp only; omega)

theorem boundedStats_poly :
    PolyT (fun p : Input => statsRun (top p) (min p.2.2 p.1.length)) :=
  boundedStats_numbered.toPolyT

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

theorem coefficient_poly :
    PolyT (fun p : Input => GIR.Linear.coefficient p.1 p.2.1 p.2.2) := coefficient_numbered.toPolyT

#print axioms miss_poly
#print axioms boundedStats_poly
#print axioms coefficient_poly
end GIR.Complexity.PolyTRetrievalCoefficient
