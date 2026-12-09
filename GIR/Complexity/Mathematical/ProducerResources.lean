import GIR.Complexity.Mathematical.UniformCount
import GIR.Complexity.ClusterFactorBudgets
import GIR.Complexity.DecoderAdviceCore

/-! Actual scheduled factor resource bounds. The mass bound is on each
factor and each product prefix, rather than on the final signed
contraction (which may vanish). No new machine instruction is assumed. -/
namespace GIR.Complexity.Mathematical.ProducerResources
open GIR.Counting GIR.Embedding GIR.RobustRetrieval
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open PreparedBatchProduction Section46

private theorem zip_mem_left (xs : List α) (ys : List Bool) (z : α × Bool)
    (hz : z ∈ xs.zip ys) : z.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons x xs ih =>
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      simp only [List.zip_cons_cons,List.mem_cons] at hz
      rcases hz with he | he
      · subst z; simp
      · exact List.mem_cons_of_mem _ (ih ys he)

def factorExponent (s : Scheme I H) (b : Nat) : Nat :=
  1+(b+1)*s.incidences.length

def colorExponent (s : Scheme I H) (b : Nat) : Nat :=
  s.variables.length+factorExponent s b*(s.predicates.length+s.incidences.length)

/-- One admitted assignment's actual factors, including remote linear
factors and complemented clause products. -/
theorem factor_mass (s : Scheme I H) (eta : H) (axis color : Nat)
    (mask : Mask) (x : Nat → Bool) (b : Nat)
    (hL : ∀ i ∈ s.incidences, ∀ remote,
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ 2^b)
    (p : Poly) (hp : p ∈ clusterFactors s eta axis color (s.incidences.zip mask) x) :
    coefficientMass p ≤ 2^(factorExponent s b) := by
  let sel := s.incidences.zip mask
  have hsel : sel.length ≤ s.incidences.length := by
    simp only [sel,List.length_zip]
    omega
  have hpow : 1+2^b ≤ 2^(b+1) := one_add_pow_two_le b
  unfold clusterFactors at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨row,_,rfl⟩ := List.mem_map.mp hp
    have h := schemeClausePart_mass_selected s eta axis row sel x (2^b)
      (fun t ht => hL t.1 (zip_mem_left _ _ t ht) false)
    have hlen := (List.length_filter_le (fun e => (s.edge e.1).1 == row) sel).trans hsel
    have h1 : (1+2^b)^((sel.filter fun e => (s.edge e.1).1 == row).length) ≤
        2^((b+1)*s.incidences.length) := by
      calc
        _ ≤ (1+2^b)^s.incidences.length := Nat.pow_le_pow_right (by omega) hlen
        _ ≤ (2^(b+1))^s.incidences.length := Nat.pow_le_pow_left hpow _
        _ = _ := (Nat.pow_mul 2 (b+1) s.incidences.length).symm
    exact h.trans ((Nat.add_le_add_left h1 1).trans (by
      unfold factorExponent
      simpa only [Nat.add_comm 1 ((b+1)*s.incidences.length)] using
        one_add_pow_two_le ((b+1)*s.incidences.length)))
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    have ht' : t ∈ sel := (List.mem_filter.mp ht).1
    have hpos : 1 ≤ s.incidences.length := by
      have hne : sel ≠ [] := by intro h; simp [h] at ht'
      have hlen : 1 ≤ sel.length := by cases h : sel with
        | nil => exact False.elim (hne h)
        | cons a as => simp
      omega
    have hb : b ≤ factorExponent s b := by
      have h := Nat.mul_le_mul_left (b+1) hpos
      unfold factorExponent
      simp only [Nat.mul_one] at h
      omega
    exact (hL t.1 (zip_mem_left _ _ t ht') true).trans
      (Nat.pow_le_pow_right (by decide) hb)

/-- One complete cluster sum has the reserved mass bound, whether or
not it is zero after local checks and signed cancellation. -/
theorem cluster_mass (s : Scheme I H) (eta gamma : H) (axis color : Nat)
    (mask : Mask) (b : Nat)
    (hL : ∀ x : Nat → Bool, ∀ i ∈ s.incidences, ∀ remote,
      coefficientMass (schemeLinearPart s eta axis remote i x) ≤ 2^b) :
    coefficientMass (schemeClusterSum s eta gamma axis color (s.incidences.zip mask)) ≤
      2^(colorExponent s b) := by
  let F := s.predicates.length+s.incidences.length
  let Q := factorExponent s b
  have hB (x : Nat → Bool) :
      coefficientMass (product s.width (clusterFactors s eta axis color (s.incidences.zip mask) x)) ≤
        2^(Q*F) := by
    let fs := clusterFactors s eta axis color (s.incidences.zip mask) x
    have hn := clusterFactors_length_le s eta axis color mask x
    calc
      _ ≤ (fs.map coefficientMass).prod := coefficientMass_product _ _
      _ ≤ (2^Q)^fs.length := prod_le_pow _ _ _ (fun p hp => factor_mass s eta axis color mask x b (hL x) p hp)
      _ ≤ (2^Q)^F := Nat.pow_le_pow_right (Nat.two_pow_pos Q) hn
      _ = _ := (Nat.pow_mul 2 Q F).symm
  have h := schemeClusterSum_mass s eta gamma axis color (s.incidences.zip mask)
    (2^(Q*F)) hB
  have hv : ((List.range s.variables.length).filter
      (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length ≤ s.variables.length := by
    simpa using List.length_filter_le _ (List.range s.variables.length)
  calc
    _ ≤ 2^((List.range s.variables.length).filter
        (fun j => ((s.variables[j]! : List Nat)[axis]!) == color)).length * 2^(Q*F) := h
    _ ≤ 2^s.variables.length*2^(Q*F) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)
    _ = _ := (Nat.pow_add 2 s.variables.length (Q*F)).symm

/-- Scheduled inner factor lists: actual degree, no duplicate physical
keys, list length and absolute mass per factor, with no abstract
decoder-size assumption. -/
theorem scheduled_inner_factors (r N : Nat) (f : Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta : List Int) (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis color : Nat) (mask : Mask) (x : Nat → Bool) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := clusterFactors s (s.unpack eta) axis color (s.incidences.zip mask) x
    let b := 3*universalK (4*r)+1
    fs.length ≤ s.predicates.length+s.incidences.length ∧
      ∀ p ∈ fs, KeysWithin (BoundedKey s.width (s.width*scheduledCap 1 r r N)) p ∧
        (keys p).Nodup ∧ coefficientMass p ≤ 2^(factorExponent s b) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  have hs := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  refine ⟨clusterFactors_length_le s (s.unpack eta) axis color mask x,?_⟩
  intro p hp
  have h := clusterFactors_support_of_valid s hs (s.unpack eta) axis color mask x p hp
  exact ⟨h.1,h.2,factor_mass s (s.unpack eta) axis color mask x _ (fun i hi remote =>
    scheduled_enumerated_linear_mass 1 r r N f (by omega) hv eta he i hi axis remote x) p hp⟩

/-- Scheduled outer factor list: the actual cluster sums, not their
filtered or signed scalar readouts. -/
theorem scheduled_outer_factors (r N : Nat) (f : Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true)
    (eta gamma : List Int)
    (he : eta ∈ adviceVectors (preparedView (scheduledPrepared 1 r r N f)).domains)
    (axis : Nat) (mask : Mask) :
    let s := preparedView (scheduledPrepared 1 r r N f)
    let fs := (List.range s.colors).map fun color =>
      schemeClusterSum s (s.unpack eta) (s.unpack gamma) axis color (s.incidences.zip mask)
    let b := 3*universalK (4*r)+1
    fs.length = s.colors ∧
      ∀ p ∈ fs, KeysWithin (BoundedKey s.width
          ((s.predicates.length+s.incidences.length)*(s.width*scheduledCap 1 r r N))) p ∧
        (keys p).Nodup ∧ coefficientMass p ≤ 2^(colorExponent s b) := by
  dsimp only
  let s := preparedView (scheduledPrepared 1 r r N f)
  have hs := scheduled_scheme_valid 1 r r N f (by decide) (by omega) (by omega) hv
  refine ⟨by simp,?_⟩
  intro p hp
  obtain ⟨color,_,rfl⟩ := List.mem_map.mp hp
  have h := clusterSum_support s hs (s.unpack eta) (s.unpack gamma) axis color mask
  exact ⟨h.1,h.2,cluster_mass s (s.unpack eta) (s.unpack gamma) axis color mask _
    (fun x i hi remote => scheduled_enumerated_linear_mass 1 r r N f (by omega) hv eta he i hi axis remote x)⟩

#print axioms factor_mass
#print axioms cluster_mass
#print axioms scheduled_inner_factors
#print axioms scheduled_outer_factors
end GIR.Complexity.Mathematical.ProducerResources
