import GIR.Complexity.Composition.PolyTContractionBound
import GIR.Complexity.Composition.PolyTDenseTraversalResources

/-! The complete prepared-data counter, on its actual input dimensions.
This discharges the executable contraction-run premise of the outer
traversal. Only numerical schedule bounds and the existing functional
model-count identity are needed for the leaf's uniform theorem. -/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork GIR.Counting GIR.Geography GIR.RobustRetrieval
open PolyTContractionRun PolyTPreparationRun ProducerControl
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def TraversalDimensions (p : PreparedOutput) (E : Nat) : Prop :=
  contextBudget p + size ((incidences p,p.2,[],true,true) : MaskControl) +
    size ((radices p,[],[],true,true) : ChoiceControl) + size (width p) +
    maskVisits p + adviceVisits p + width p ≤ E ∧
  ∀ e ∈ digits p, ∀ i ∈ List.range (width p), ∀ g ∈ digits p, ∀ m ∈ selections p,
    DimensionBound ((((p,e),i),g),m) E

private def Within (b : Budget) (N : Nat) : Prop := b.time ≤ N ∧ b.space ≤ N ∧ b.bits ≤ N
private def liftBudget (E N : Nat) : Nat := (E+1)*(N+10)+10*E+10

private theorem sumBudget_le (J N E : Nat) (hJ : J ≤ E) :
    sumBudget J N ≤ 5+E*(N+5) := by
  unfold sumBudget
  have h : len (0:Int) = 5 := rfl
  rw [h]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ) _

private theorem maskBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (maskBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  obtain ⟨hT,hS,hB⟩ := hb
  have hJ : maskVisits p ≤ E := by omega
  have hs := sumBudget_le (maskVisits p) b.bits E hJ
  have hsum := hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (Nat.add_le_add_right hB 5)) 5)
  have ht := Nat.mul_le_mul hJ (Nat.add_le_add_right hT 1)
  unfold Within maskBudget liftBudget
  dsimp only
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hsum ht ⊢
  omega

private theorem choiceBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (choiceBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  obtain ⟨hT,hS,hB⟩ := hb
  have hJ : adviceVisits p ≤ E := by omega
  have hs := sumBudget_le (adviceVisits p) b.bits E hJ
  have hsum := hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (Nat.add_le_add_right hB 5)) 5)
  have ht := Nat.mul_le_mul hJ (Nat.add_le_add_right hT 1)
  unfold Within choiceBudget liftBudget
  dsimp only
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hsum ht ⊢
  omega

private theorem axisBudget_within (p : PreparedOutput) (b : Budget) (E N : Nat)
    (h : TraversalDimensions p E) (hb : Within b N) : Within (axisBudget p b) (liftBudget E N) := by
  obtain ⟨h,_⟩ := h
  obtain ⟨hT,hS,hB⟩ := hb
  have hJ : width p ≤ E := by omega
  have hs := sumBudget_le (width p) b.bits E hJ
  have hsum := hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left E (Nat.add_le_add_right hB 5)) 5)
  have ht := Nat.mul_le_mul hJ (Nat.add_le_add_right hT 1)
  unfold Within axisBudget liftBudget
  dsimp only
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hsum ht ⊢
  omega

private def fullBudget (B : Nat → Nat) (E : Nat) : Nat :=
  liftBudget E (liftBudget E (liftBudget E (liftBudget E (B E))))
private theorem lift_pb {B : Nat → Nat} (hB : PB B) : PB (fun E => liftBudget E (B E)) :=
  (((PB.id'.add (PB.const 1)).mul (hB.add (PB.const 10))).add ((PB.const 10).mul PB.id')).add (PB.const 10)
private theorem full_pb {B : Nat → Nat} (hB : PB B) : PB (fullBudget B) :=
  lift_pb (lift_pb (lift_pb (lift_pb hB)))

/-- This is the same executable body certified in v8. A single fixed
polynomial in its charged dimensions now bounds both run resources.
No supplied contraction oracle or run witness remains. -/
theorem preparedCounter_polynomial_in_traversalDimensions : ∃ F : Nat → Nat, PB F ∧
    ∀ (p : Prepared) (c E : Nat), p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      TraversalDimensions (encodePrepared p,c) E →
      (body PolyTContractionRun.machine).Runs (encodePrepared p,c) (F E) (F E)
        (countWithScheme (preparedView p) c).toNat := by
  obtain ⟨B,hB,_,h⟩ := contraction_polynomial_in_dimensions
  refine ⟨fullBudget B,full_pb hB,?_⟩
  intro p c E hn hk hd
  let q : PreparedOutput := (encodePrepared p,c)
  let b : Budget := ⟨B E,B E,B E⟩
  have hR : ContractRuns PolyTContractionRun.machine q (specification p c) b := by
    intro e he i hi g hg m hm
    exact h p c e g i m E hn hk (hd.2 e he i hi g hg m hm)
  have hr := body_runs_exact PolyTContractionRun.machine p c b hR
  have h0 : Within b (B E) := ⟨le_rfl,le_rfl,le_rfl⟩
  have h1 := maskBudget_within q b E (B E) hd h0
  have h2 := choiceBudget_within q _ E _ hd h1
  have h3 := axisBudget_within q _ E _ hd h2
  have h4 := choiceBudget_within q _ E _ hd h3
  exact hr.mono h4.1 h4.2.1

#print axioms preparedCounter_polynomial_in_traversalDimensions
end GIR.Complexity.PolyTDenseTraversal
