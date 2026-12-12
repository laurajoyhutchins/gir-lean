import GIR.Complexity.Composition.PolyTDFSOrbit
import GIR.Complexity.Composition.PolyTDFSLeafAdmission
import GIR.Complexity.Composition.PolyTDFSVisitBound
import ToTuring.Bound
import GIR.Complexity.Representation.EncodedSize

/-! Polynomial bound on the actual encoded frontier; the derivation is not stored. -/
namespace GIR.Complexity.PolyTDFS
open Groundwork Stepped GIR.CNF PolyTSparsificationSyntax PolyTScheduledWidth
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
set_option maxHeartbeats 1000000

def clauseCountBound (n : Nat) := 4*(2*n+1)^3
def formulaSizeBound (n : Nat) := clauseCountBound n*(3*(n+3)+2)+1
def frontierSizeBound (n : Nat) := 3*clauseCountBound n*(formulaSizeBound n+1)+1
def visitSizeBound (n : Nat) := (2*n+1)+(256*(n+3)^2+1)+formulaSizeBound n+frontierSizeBound n

theorem normalized_clause_count {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    f.length ≤ clauseCountBound n := by
  rw [hv.clause_length]
  exact SparsePriority.clause_card_le F 3 hv.width

theorem normalized_mass_bound {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    SunflowerBranch.literalMass F ≤ 3*clauseCountBound n := by
  unfold SunflowerBranch.literalMass
  calc
    _ ≤ ∑ C ∈ F, (3 : Nat) := Finset.sum_le_sum (fun C hc => hv.width C hc)
    _ = F.card*3 := by simp
    _ ≤ _ := by rw [← hv.clause_length,Nat.mul_comm 3]; exact Nat.mul_le_mul_right 3 (normalized_clause_count hv)

theorem normalized_formula_size {n : Nat} {f : Formula} {F : TFormula n} (hv : Normalized f F) :
    size f ≤ formulaSizeBound n := by
  have hcl : ∀ c ∈ f, size c ≤ 3*(n+3)+1 := by
    intro c hc
    have hli : ∀ l ∈ c, size l ≤ n+2 := by
      intro l hl
      have h := EncodedSize.size_nat_value l.1
      have hr := hv.literal_in_range hc hl
      rw [size_prod,size_bool]
      omega
    exact (EncodedSize.list_size_bound c (n+2) hli).trans (by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hv.literal_width hc)) 1)
  exact (EncodedSize.list_size_bound f _ hcl).trans (by
    unfold formulaSizeBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (normalized_clause_count hv)) 1)

theorem scale_le (n : Nat) : scheduleScale n ≤ n+3 := by
  unfold scheduleScale
  have h₁ := Nat.log2_le_self (n+2)
  have h₂ := Nat.log2_le_self (n+2).log2
  omega

theorem visitContext_size_le {a : Ambient} {x : Visit} (hg : GoodVisit a (sparsificationThreshold a.length) x)
    (hp : (Visit.pendingFormulas x).length ≤ 3*clauseCountBound a.length) : size x ≤ visitSizeBound a.length := by
  obtain ⟨ha,hm,⟨F,hF⟩,hrest⟩ := hg
  have hamb : size x.1 ≤ 2*a.length+1 := by
    rw [ha]
    have h := EncodedSize.list_size_bound a 1 (fun u _ => by simp)
    exact Nat.le_trans h (by simp [Nat.mul_comm])
  have hth : size x.2.1 ≤ 256*(a.length+3)^2+1 := by
    rw [hm]
    exact (EncodedSize.size_nat_value _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (scale_le _) 2)) 1)
  have hf := normalized_formula_size hF
  have hpend : size x.2.2.2 ≤ frontierSizeBound a.length := by
    apply (EncodedSize.list_size_bound _ _ (fun f hf => by obtain ⟨G,hG⟩ := hrest f hf; exact normalized_formula_size hG)).trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) 1
  simp only [size_prod]
  unfold visitSizeBound
  omega

theorem visitSizeBound_poly : PB visitSizeBound := by
  unfold visitSizeBound frontierSizeBound formulaSizeBound clauseCountBound
  exact PB.add (PB.add (PB.add (PB.add (PB.mul (PB.const 2) PB.id') (PB.const 1))
    (PB.add (PB.mul (PB.const 256) (PB.pow (PB.add PB.id' (PB.const 3)) 2)) (PB.const 1)))
    (PB.add (PB.mul (PB.mul (PB.const 4) (PB.pow (PB.add (PB.mul (PB.const 2) PB.id') (PB.const 1)) 3))
    (PB.add (PB.mul (PB.const 3) (PB.add PB.id' (PB.const 3))) (PB.const 2))) (PB.const 1)))
    (PB.add (PB.mul (PB.mul (PB.const 3) (PB.mul (PB.const 4) (PB.pow (PB.add (PB.mul (PB.const 2) PB.id') (PB.const 1)) 3)))
      (PB.add (PB.add (PB.mul (PB.mul (PB.const 4) (PB.pow (PB.add (PB.mul (PB.const 2) PB.id') (PB.const 1)) 3))
      (PB.add (PB.mul (PB.const 3) (PB.add PB.id' (PB.const 3))) (PB.const 2))) (PB.const 1)) (PB.const 1))) (PB.const 1))

#print axioms normalized_mass_bound
#print axioms normalized_formula_size
#print axioms visitContext_size_le
#print axioms visitSizeBound_poly
end GIR.Complexity.PolyTDFS
