import GIR.Complexity.Composition.PolyTContractionResources

/-! One polynomial budget for the actual compiled single-contraction
machine. The remaining premises are physical dimensions and cursor visits,
not execution or coefficient-size assumptions. -/
namespace GIR.Complexity.PolyTContractionRun
open Groundwork Groundwork.Stepped GIR.Algebra GIR.Algebra.OwnershipQuotient
open GIR.Geography GIR.RobustRetrieval GIR.Scheme GIR.Counting
open PolyTDenseTraversal PolyTContractionTable PolyTPreparationRun
open PolyTDensePair PolyTTraversal ProducerControl PolyTDenseProduct
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def allocated (x : ContractInput) : ColorInput :=
  (x,(radixWeights (cap x) (axis x),List.replicate (cells (cap x) (axis x)) 0))

def DimensionBound (x : ContractInput) (E : Nat) : Prop :=
  size x ≤ E ∧ size (allocated x) ≤ E ∧
  axis x+1+cells (cap x) (axis x) ≤ E ∧ allocationBudget (cap x) (axis x) ≤ E ∧
  colors (allocated x) ≤ E ∧
  ∀ i ∈ List.range (colors (allocated x)),
    let y : ClusterInput := (allocated x,i)
    size y + size (((vars y).length,(vars y).length,[],true,true) : MaskControl)
      + 4*(2*maskNodeCount (vars y).length (vars y).length) ≤ E

private def exponent (P : Nat → Nat) (E : Nat) : Nat := P (4*E+1)+E
private def tableBudget (E Q : Nat) : Nat := E*(3*(Q+1)+7)+2
private def resultBudget (P : Nat → Nat) (E : Nat) : Nat := 3*(E*exponent P E+1)+5
def contractionBudget (P : Nat → Nat) (E : Nat) : Nat :=
  E*(2*E+1)+10*E+3*tableBudget E (E*exponent P E)+
    3*tableBudget E (exponent P E)+resultBudget P E+20

def contractionBudgetPolynomial {P : Nat → Nat} (hP : PBWitness P) : PBWitness (contractionBudget P) := by
  let hQ : PBWitness (exponent P) := (hP.comp (((PBWitness.const 4).mul PBWitness.id').add (PBWitness.const 1))).add PBWitness.id'
  let hEQ : PBWitness (fun E => E*exponent P E) := PBWitness.id'.mul hQ
  let ht (q : Nat → Nat) (hq : PBWitness q) : PBWitness (fun E => tableBudget E (q E)) :=
    (PBWitness.id'.mul (((PBWitness.const 3).mul (hq.add (PBWitness.const 1))).add (PBWitness.const 7))).add (PBWitness.const 2)
  let hR : PBWitness (resultBudget P) := ((PBWitness.const 3).mul (hEQ.add (PBWitness.const 1))).add (PBWitness.const 5)
  exact ((((((PBWitness.id'.mul (((PBWitness.const 2).mul PBWitness.id').add (PBWitness.const 1))).add
    ((PBWitness.const 10).mul PBWitness.id')).add ((PBWitness.const 3).mul (ht _ hEQ))).add
    ((PBWitness.const 3).mul (ht _ hQ))).add hR).add (PBWitness.const 20))

private theorem budget_pb (P : Nat → Nat) (hP : PB P) : PB (contractionBudget P) := by
  obtain ⟨d,hd⟩ := hP
  exact (contractionBudgetPolynomial (P:=P) ⟨fun _ => (d,d),hd⟩).toPB

private theorem bound_mono (P : Nat → Nat) (hP : Monotone P) : Monotone (contractionBudget P) := by
  intro a b hab
  have hQ : exponent P a ≤ exponent P b := Nat.add_le_add (hP (by omega)) hab
  have hEQ := Nat.mul_le_mul hab hQ
  have ht {x y : Nat} (h : x ≤ y) : tableBudget a x ≤ tableBudget b y := by
    unfold tableBudget
    exact Nat.add_le_add_right (Nat.mul_le_mul hab (by omega)) _
  have h1 := ht hEQ
  have h2 := ht hQ
  have h3 : a*(2*a+1) ≤ b*(2*b+1) := Nat.mul_le_mul hab (by omega)
  unfold contractionBudget resultBudget
  omega

/-- Exact stepped time envelope from allocation, color traversal and readout.
Coefficient storage is charged separately by the space certificate. -/
def contractionTimeWithVisits (A V : Nat) : Nat :=
  A+1+(V*(2*V+1)+1+1)

def contractionTimeBound (E : Nat) : Nat :=
  contractionTimeWithVisits E E

theorem contractionTimeBound_poly : PB contractionTimeBound :=
  (PB.id'.add (PB.const 1)).add
    (((PB.id'.mul (((PB.const 2).mul PB.id').add (PB.const 1))).add
      (PB.const 1)).add (PB.const 1))

/-- Separate the explicit quadratic step charge from the polynomial
reachable-state and output-size charges, for the same actual run. -/
theorem contraction_polynomial_in_dimensions_with_visits_of (w : IncrementBound) :
    let B := contractionBudget w.bound
    
    (∀ E, contractionTimeBound E ≤ B E) ∧
    ∀ (p : Prepared) (c : Nat) (e g : List Nat) (i : Nat) (m : Mask) E A V,
      p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
      DimensionBound x E →
      axis x+1+cells (cap x) (axis x) ≤ A →
      colors (allocated x) ≤ V →
      (∀ j ∈ List.range (colors (allocated x)),
        let y : ClusterInput := (allocated x,j)
        2*maskNodeCount (vars y).length (vars y).length ≤ V) →
      machine.Runs x (contractionTimeWithVisits A V) (B E) (specification p c x) ∧
        len (specification p c x) ≤ B E := by
  let P := w.bound
  have hP := w.le
  refine ⟨?_,?_⟩
  · intro E
    unfold contractionTimeBound contractionTimeWithVisits contractionBudget
    omega
  intro p c e g i m E A V hn hk
  dsimp only
  let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
  intro hdim hAlloc hColorV hClusterV
  change DimensionBound x E at hdim
  obtain ⟨hx,hy,ht,hs,hcolor,hcluster⟩ := hdim
  let y := allocated x
  change size y ≤ E at hy
  change colors y ≤ E at hcolor
  change ∀ j ∈ List.range (colors y),
    let v : ClusterInput := (y,j)
    size v + size (((vars v).length,(vars v).length,[],true,true) : MaskControl) + 4*(2*maskNodeCount (vars v).length (vars v).length) ≤ E at hcluster
  let D := cells (cap x) (axis x)
  have hD : D ≤ E := by
    change axis x+1+D ≤ E at ht
    omega
  have hz : y.2.2 = List.replicate D 0 := by rfl
  have hJ : ∀ j ∈ List.range (colors y),
      let v : ClusterInput := (y,j)
      2*maskNodeCount (vars v).length (vars v).length ≤ E := by
    intro j hj
    have h := hcluster j hj
    dsimp only at h ⊢
    omega
  have hA := alloc_runs_bounded x
  have hc := color_runs_bounded_with_visits P hP y D E V hz hD hcolor hcluster hJ hColorV hClusterV
  let a := colorValue y
  let Q := exponent P E
  let F := tableBudget E (E*Q)
  let G := tableBudget E Q
  let R := resultBudget P E
  have hf : D*(3*(E*Q+1)+7)+2 ≤ F := by
    unfold F tableBudget
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hD) _
  have hg : D*(3*(Q+1)+7)+2 ≤ G := by
    unfold G tableBudget
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hD) _
  have hr : len (readout (y,a)) ≤ R := readout_len y a (E*Q) hc.2.2
  have ha : size a ≤ F := by
    have h := len_of_mass a (E*Q) hc.2.2
    have hl : a.length = D := hc.2.1
    rw [hl] at h
    exact (by
      have hsize : size a ≤ len a := by
        induction a with
        | nil => decide
        | cons z zs ih =>
          rw [size_cons,len_cons]
          have hz := PolyTContextLoop.size_int_le_len z
          omega
      exact hsize.trans (h.trans hf))
  have hread := ofFun_runs readout (y,a)
  have hread' : (ofFun readout).Runs (y,a) 1 (E+F+R+1) (readout (y,a)) := by
    apply hread.mono le_rfl
    have hb := (PolyTContextLoop.size_int_le_len _).trans hr
    have hinput : size (y,a) ≤ E+F := by change size y+size a ≤ E+F; omega
    omega
  have hc' : colorTable.Runs y (V*(2*V+1)) (3*E+F+G+4) a :=
    hc.1.mono le_rfl (by change E+(D*(3*(E*Q+1)+7)+2)+(2*E+(D*(3*(Q+1)+7)+2)+3)+1 ≤ _; omega)
  have ha' : alloc.Runs x A E y.2 := hA.mono hAlloc hs
  have hrun := bind_runs ha' (bind_runs hc' hread')
  obtain ⟨T,S,hex⟩ := contraction_returns_owned_sum p c e g i m hn hk
  have hrun' : machine.Runs x (contractionTimeWithVisits A V)
      (max (size x+E) (max (size y+(3*E+F+G+4)) (E+F+R+1)+1)+1) (readout (y,a)) := hrun
  have he := hrun'.unique hex
  rw [he] at hr hrun'
  change len (specification p c x) ≤ R at hr
  refine ⟨hrun'.mono le_rfl ?_,?_⟩
  · change _ ≤ E*(2*E+1)+10*E+3*F+3*G+R+20
    omega
  · change len (specification p c x) ≤ E*(2*E+1)+10*E+3*F+3*G+R+20
    omega

theorem contraction_polynomial_in_dimensions_with_visits :
    ∃ B : Nat → Nat, PB B ∧ Monotone B ∧
    (∀ E, contractionTimeBound E ≤ B E) ∧
    ∀ (p : Prepared) (c : Nat) (e g : List Nat) (i : Nat) (m : Mask) E A V,
      p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
      DimensionBound x E →
      axis x+1+cells (cap x) (axis x) ≤ A →
      colors (allocated x) ≤ V →
      (∀ j ∈ List.range (colors (allocated x)),
        let y : ClusterInput := (allocated x,j)
        2*maskNodeCount (vars y).length (vars y).length ≤ V) →
      machine.Runs x (contractionTimeWithVisits A V) (B E) (specification p c x) ∧
        len (specification p c x) ≤ B E := by
  obtain ⟨w⟩ := incrementBound_nonempty
  obtain ⟨ht,hr⟩ := contraction_polynomial_in_dimensions_with_visits_of w
  exact ⟨contractionBudget w.bound,(contractionBudgetPolynomial w.polynomial).toPB,
    bound_mono w.bound w.monotone,ht,hr⟩

/-- Specialization where all dimensions and visit bounds share one envelope. -/
theorem contraction_polynomial_in_dimensions_split :
    ∃ B : Nat → Nat, PB B ∧ Monotone B ∧
    (∀ E, contractionTimeBound E ≤ B E) ∧
    ∀ (p : Prepared) (c : Nat) (e g : List Nat) (i : Nat) (m : Mask) E,
      p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
      DimensionBound x E →
      machine.Runs x (contractionTimeBound E) (B E) (specification p c x) ∧
        len (specification p c x) ≤ B E := by
  obtain ⟨B,hB,hmono,hT,h⟩ := contraction_polynomial_in_dimensions_with_visits
  refine ⟨B,hB,hmono,hT,?_⟩
  intro p c e g i m E hn hk
  dsimp only
  intro hd
  obtain ⟨hx,hy,ha,hs,hc,hcl⟩ := hd
  exact h p c e g i m E E E hn hk ⟨hx,hy,ha,hs,hc,hcl⟩ ha hc
    (fun j hj => by have h' := hcl j hj; dsimp only at h' ⊢; omega)

/-- Common-envelope interface for callers that do not yet distinguish
time and space. It is a consequence of the split certificate. -/
theorem contraction_polynomial_in_dimensions : ∃ B : Nat → Nat, PB B ∧ Monotone B ∧
    ∀ (p : Prepared) (c : Nat) (e g : List Nat) (i : Nat) (m : Mask) E,
      p.keys.Nodup → (∀ u ∈ p.keys, weight u ≤ p.d) →
      let x : ContractInput := (((((encodePrepared p,c),e),i),g),m)
      DimensionBound x E →
      machine.Runs x (B E) (B E) (specification p c x) ∧
        len (specification p c x) ≤ B E := by
  obtain ⟨B,hB,hmono,hT,h⟩ := contraction_polynomial_in_dimensions_split
  refine ⟨B,hB,hmono,?_⟩
  intro p c e g i m E hn hk
  dsimp only
  intro hd
  obtain ⟨hr,hbits⟩ := h p c e g i m E hn hk hd
  exact ⟨hr.mono (hT E) le_rfl,hbits⟩

#print axioms contraction_polynomial_in_dimensions_with_visits
#print axioms contraction_polynomial_in_dimensions_split
#print axioms contraction_polynomial_in_dimensions
end GIR.Complexity.PolyTContractionRun
