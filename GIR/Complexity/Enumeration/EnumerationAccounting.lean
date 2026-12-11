import GIR.Counting.AdviceEnumeration

/-! Exact callback counts for the actual streamed counting folds.
The counts are not bit costs: a callback, prefixRev extension, or branch
may have nonconstant cost. -/
namespace GIR.Complexity
open GIR.Counting GIR.Algebra GIR.Scheme GIR.RobustRetrieval

def maskLeafCount : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, cap => maskLeafCount n cap +
      (if cap = 0 then 0 else maskLeafCount n (cap-1))

theorem foldMasks_count (n cap : Nat) (prefixRev : Mask) (z : Nat) :
    foldMasks (fun _ a => a+1) n cap prefixRev z = z+maskLeafCount n cap := by
  induction n generalizing cap prefixRev z with
  | zero => rfl
  | succ n ih =>
    by_cases h : cap = 0
    · simp [foldMasks, maskLeafCount, ih, h]
    · simp [foldMasks, maskLeafCount, ih, h, Nat.add_assoc]

theorem maskLeafCount_pos (n cap : Nat) : 0 < maskLeafCount n cap := by
  induction n generalizing cap with
  | zero => simp [maskLeafCount]
  | succ n ih =>
    have h := ih cap
    simp only [maskLeafCount]
    omega

/-- Every recursive invocation of the actual mask traversal (including its
root and terminal callbacks) is counted by this recurrence. -/
def maskNodeCount : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, cap => 1+maskNodeCount n cap +
      (if cap = 0 then 0 else maskNodeCount n (cap-1))

theorem maskNodeCount_le (n cap : Nat) :
    maskNodeCount n cap ≤ (n+1)*maskLeafCount n cap := by
  induction n generalizing cap with
  | zero => simp [maskNodeCount,maskLeafCount]
  | succ n ih =>
    have h₀ := ih cap
    have h₁ := ih (cap-1)
    have hp := maskLeafCount_pos n cap
    by_cases h : cap = 0
    · subst cap
      simp only [maskNodeCount,maskLeafCount,ite_true,Nat.add_zero]
      rw [show n+1+1 = (n+1)+1 by rfl, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [maskNodeCount,maskLeafCount,h,ite_false]
      rw [Nat.mul_add, Nat.add_mul (n+1) 1, Nat.add_mul (n+1) 1]
      simp only [Nat.one_mul]
      omega

private theorem foldl_add_const (xs : List α) (b z : Nat) :
    xs.foldl (fun a _ => a+b) z = z+xs.length*b := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Actual advice callback multiplicity, including repeated domain entries
if present. It does not assume nonempty domains or distinct advice. -/
theorem foldChoices_count (ds : List (List α)) (prefixRev : List α) (z : Nat) :
    foldChoices (fun _ a => a+1) ds prefixRev z =
      z+(ds.map List.length).prod := by
  induction ds generalizing prefixRev z with
  | nil => rfl
  | cons dom rest ih =>
    simp only [foldChoices, List.map_cons, List.prod_cons]
    have he : (fun (a : Nat) (v : α) => foldChoices (fun _ b => b+1)
        rest (v::prefixRev) a) = fun a _ => a+(rest.map List.length).prod := by
      funext a v
      exact ih (v::prefixRev) a
    rw [he, foldl_add_const]

example : foldMasks (fun _ a => a+1) 5 2 [] 0 = 16 := by decide
example : maskNodeCount 0 3 = 1 := by decide
example : foldChoices (fun (_ : List Int) a => a+1) [[1,2],[3,4,5]] [] 0 = 6 := by decide
example : foldChoices (fun (_ : List Int) a => a+1) [[1,2],[]] [] 0 = 0 := by decide

#print axioms foldMasks_count
#print axioms maskLeafCount_pos
#print axioms maskNodeCount_le
#print axioms foldChoices_count
def domainCard (ds : List (List α)) : Nat := (ds.map List.length).prod

theorem foldChoices_charge (ds : List (List α)) (prefixRev : List α)
    (z c : Nat) :
    foldChoices (fun _ a => a+c) ds prefixRev z = z+domainCard ds*c := by
  induction ds generalizing prefixRev z with
  | nil => simp [foldChoices,domainCard]
  | cons dom ds ih =>
    simp only [foldChoices]
    have he : (fun (a : Nat) (v : α) =>
        foldChoices (fun _ b => b+c) ds (v::prefixRev) a) =
        fun a _ => a+domainCard ds*c := by
      funext a v
      exact ih (v::prefixRev) a
    rw [he,foldl_add_const]
    simp [domainCard,Nat.mul_assoc]

theorem foldMasks_charge (n cap : Nat) (prefixRev : Mask) (z c : Nat) :
    foldMasks (fun _ a => a+c) n cap prefixRev z =
      z+maskLeafCount n cap*c := by
  induction n generalizing cap prefixRev z with
  | zero => simp [foldMasks,maskLeafCount]
  | succ n ih =>
    by_cases hc : cap = 0
    · simp [foldMasks,maskLeafCount,ih,hc]
    · simp [foldMasks,maskLeafCount,ih,hc,Nat.add_mul,Nat.add_assoc]

end GIR.Complexity
