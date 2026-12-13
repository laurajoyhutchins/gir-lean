import GIR.Complexity.Geography.PolyTIncidenceProduction

/-! Finite placement arithmetic. The width is carried as a list of unit
values; its construction is charged separately. No rank-sized enumeration
or bit-cost assumption on arbitrary binary exponents is used. -/
namespace GIR.Complexity.PolyTPlacementArithmetic
open Groundwork GIR.Geography GIR.RobustRetrieval
open PolyTRetrievalCoefficient

abbrev BinomInput := List Unit × Nat

def binomFromWidth (p : BinomInput) : Nat :=
  (statsRun p.1.length (min p.2 (p.1.length+1))).1

theorem binomFromWidth_eq (p : BinomInput) :
    binomFromWidth p = (statsRun p.1.length p.2).1 := by
  unfold binomFromWidth
  rw [statsRun_correct,statsRun_correct]
  dsimp only
  by_cases h : p.2 ≤ p.1.length+1
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega),binom_gt _ _ (by omega),binom_gt _ _ (by omega)]

/-- The existing consecutive-binomial fold, with at most width+1 rounds.
Both the retained coefficient and its prefix sum fit the proved bit bound. -/
theorem binomFromWidth_poly : PolyT binomFromWidth := by
  let cutoff : BinomInput → Nat := fun p => min p.2 (p.1.length+1)
  have hu : Unary cutoff := Unary.of_le
    (Unary.add (Unary.of_length (PolyT.id'.fst : PolyT (fun p : BinomInput => p.1))) (Unary.const 1))
    (by unfold cutoff; fun_prop) (fun p => Nat.min_le_right _ _)
  apply PolyT.fst (statsRun_poly (by fun_prop) hu ?_)
  intro p
  rcases p with ⟨w,j⟩
  rw [len_pair,len_units]
  dsimp only; omega

abbrev UnrankState := List Unit × Nat × Nat × Mask
abbrev UnrankInput := List Unit × Nat × Nat

def unrankStep (s : UnrankState) : UnrankState :=
  let w := s.1.tail
  let z := binomFromWidth (w,s.2.1)
  if s.2.2.1 < z then (w,s.2.1,s.2.2.1,false :: s.2.2.2)
  else (w,s.2.1-1,s.2.2.1-z,true :: s.2.2.2)

attribute [local fun_prop] binomFromWidth_poly

theorem unrankStep_poly : PolyT unrankStep := by
  unfold unrankStep
  fun_prop

theorem unrankStep_len (s : UnrankState) : len (unrankStep s) ≤ len s + 3 := by
  rcases s with ⟨w,j,r,acc⟩
  have hw : len w.tail ≤ len w := by cases w <;> simp [len_units]
  have hj := len_nat_mono (Nat.sub_le j 1)
  have hr := len_nat_mono (Nat.sub_le r (binomFromWidth (w.tail,j)))
  unfold unrankStep
  dsimp only
  split <;> simp only [len_pair,len_bools,List.length_cons] <;> omega

def unrankFromWidth (p : UnrankInput) : Mask :=
  (p.1.foldl (fun s (_ : Unit) => unrankStep s) (p.1,p.2.1,p.2.2,[])).2.2.2.reverse

theorem unrankFromWidth_poly : PolyT unrankFromWidth := by
  have h : PolyT (fun p : UnrankInput =>
      p.1.foldl (fun s (_ : Unit) => unrankStep s) (p.1,p.2.1,p.2.2,[])) := by
    exact PolyT.foldl_add (g := fun (_ : UnrankInput) s (_ : Unit) => unrankStep s)
      (by fun_prop) (by fun_prop)
      (PolyT.comp (g := fun q : UnrankInput × UnrankState × Unit => q.2.1) unrankStep_poly (by fun_prop))
      ⟨fun _ => 3, PB.const 3, fun _ s _ _ => unrankStep_len s⟩
  exact PolyT.reverse h.snd.snd.snd

private theorem unrankFold_eq (w : List Unit) (j r : Nat) (acc : Mask) :
    (w.foldl (fun s (_ : Unit) => unrankStep s) (w,j,r,acc)).2.2.2 =
      (unrank w.length j r).reverse ++ acc := by
  induction w generalizing j r acc with
  | nil => rfl
  | cons a w ih =>
    rw [List.foldl_cons, List.length_cons, unrank]
    have hs : unrankStep (a::w,j,r,acc) =
        if r < (statsRun w.length j).1 then (w,j,r,false::acc)
        else (w,j-1,r-(statsRun w.length j).1,true::acc) := by
      unfold unrankStep
      simp only [List.tail_cons,binomFromWidth_eq]
    rw [hs]
    by_cases h : r < (statsRun w.length j).1
    · simp only [h,ite_true,List.reverse_cons,ih,List.append_assoc,List.singleton_append]
    · simp only [h,ite_false,List.reverse_cons,ih,List.append_assoc,List.singleton_append]

theorem unrankFromWidth_eq (p : UnrankInput) :
    unrankFromWidth p = unrank p.1.length p.2.1 p.2.2 := by
  unfold unrankFromWidth
  rw [unrankFold_eq,List.append_nil,List.reverse_reverse]

abbrev DigitsInput := Nat × List Unit × Nat

private theorem digits_range (g u j : Nat) :
    digits g u j = (List.range u).map (fun a => (j / g^a) % g) := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    rw [digits,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp only [Nat.pow_zero,Nat.div_one]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_def, Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem digitsFromWidth_poly : PolyT (fun p : DigitsInput => digits p.1 p.2.1.length p.2.2) := by
  have hr : PolyT (fun p : DigitsInput => List.range p.2.1.length) :=
    PolyT.range (Unary.of_length PolyT.id'.snd.fst)
  have hstep : PolyT (fun p : DigitsInput × Nat => (p.1.2.2 / p.1.1^p.2) % p.1.1) :=
    PolyT.mod (PolyT.div_pow (by fun_prop) (by fun_prop) PolyT.id'.snd) (by fun_prop)
  exact (PolyT.map (f := fun (p : DigitsInput) a => (p.2.2 / p.1^a) % p.1) hstep hr).congr
    (fun p => (digits_range p.1 p.2.1.length p.2.2).symm)

theorem vertexColorFromWidth_poly :
    PolyT (fun p : DigitsInput => vertexColor p.1 p.2.1.length p.2.2) := by
  have hp : PolyT (fun p : DigitsInput => p.1 ^ p.2.1.length) :=
    PolyT.pow_unary PolyT.id'.fst (Unary.of_length PolyT.id'.snd.fst)
  have hm : PolyT (fun p : DigitsInput => p.2.2 % p.1^p.2.1.length) :=
    PolyT.mod (by fun_prop) hp
  exact PolyT.comp (g := fun p : DigitsInput => (p.1,p.2.1,p.2.2 % p.1^p.2.1.length))
    digitsFromWidth_poly (PolyT.prodMk PolyT.id'.fst (PolyT.prodMk PolyT.id'.snd.fst hm))

#print axioms digitsFromWidth_poly
#print axioms vertexColorFromWidth_poly
#print axioms binomFromWidth_poly
#print axioms binomFromWidth_eq
#print axioms unrankFromWidth_poly
#print axioms unrankFromWidth_eq
end GIR.Complexity.PolyTPlacementArithmetic
