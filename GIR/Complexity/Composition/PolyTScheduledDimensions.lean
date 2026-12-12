import GIR.Complexity.Composition.PolyTScheduledArithmetic
import GIR.Complexity.Composition.PolyTPreparedDimensions
import GIR.Complexity.Parameters.UniformParameters
import GIR.Complexity.Enumeration.MaskBound
import GIR.Complexity.Composition.PolyTAssignmentCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The exact numerical schedule for the already-compiled prepared counter.
The mask rate proofs are extracted from the upstream NestedVisits and
UniformBatchRate modules, without their legacy serialized-batch imports.
-/
namespace GIR.Complexity.PolyTDenseTraversal
open Groundwork GIR.Geography GIR.RobustRetrieval GIR.Counting GIR.Scheme
open GIR.Algebra.OwnershipQuotient PolyTPreparationRun ProducerControl
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem maskLeafCount_width_mono (E D cap : Nat) (h : E ≤ D) :
    maskLeafCount E cap ≤ maskLeafCount D cap := by
  induction h with
  | refl => exact le_rfl
  | @step D h ih =>
    apply ih.trans
    simp only [maskLeafCount]
    omega

theorem maskLeafCount_padded_rate (E D r : Nat) (hE : E ≤ D)
    (hD : 0 < D) (hr : 0 < r) :
    (maskLeafCount E (D/r) : ℝ) ≤
      ((D/r : Nat) + 1 : ℝ) * (4*(r : ℝ))^((D : ℝ)/(r : ℝ)) := by
  let q : ℝ := (D : ℝ)/(r : ℝ)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hq : 0 < q := div_pos hD' hr'
  have hqD : q ≤ (D : ℝ) := by
    dsimp [q]
    apply (div_le_iff₀ hr').mpr
    have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hc : ((D/r : Nat) : ℝ) ≤ q := by
    dsimp [q]
    apply (le_div_iff₀ hr').mpr
    exact_mod_cast Nat.div_mul_le_self D r
  have hmon : (maskLeafCount E (D/r) : ℝ) ≤ maskLeafCount D (D/r) := by
    exact_mod_cast maskLeafCount_width_mono E D (D/r) hE
  have he : 4*(D : ℝ)/q = 4*(r : ℝ) := by
    dsimp [q]
    field_simp
  exact hmon.trans (by simpa only [he,q] using maskLeafCount_rpow_le D (D/r) hq hqD hc)

private theorem maskLeafCount_zero_cap (E : Nat) : maskLeafCount E 0 = 1 := by
  induction E with
  | zero => rfl
  | succ E ih => simp [maskLeafCount, ih]

/-- Round the existing analytic estimate upward once, after multiplying
the incidence bound by the binary logarithmic factor. -/
theorem maskLeafCount_integer_rate (E D r L : Nat)
    (hE : E ≤ D) (hr : 0 < r) (hbase : 4*r ≤ 2^L) :
    maskLeafCount E (D/r) ≤ (D/r+1)*2^(D*L/r+1) := by
  by_cases hD : D = 0
  · have hz : E = 0 := by omega
    subst D
    subst E
    simp [maskLeafCount]
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hbase' : 4*(r : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hbase
  have hq : 0 ≤ (D : ℝ)/(r : ℝ) := by positivity
  have hround : D*L ≤ (D*L/r+1)*r := by
    have hm := Nat.mod_lt (D*L) hr
    have he := Nat.mod_add_div (D*L) r
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (D*L/r) r]
    omega
  have hround' : (D : ℝ)*(L : ℝ) ≤ ((D*L/r+1 : Nat) : ℝ)*(r : ℝ) := by
    exact_mod_cast hround
  have hx : (L : ℝ)*((D : ℝ)/(r : ℝ)) ≤ ((D*L/r+1 : Nat) : ℝ) := by
    calc
      _ = ((D : ℝ)*(L : ℝ))/(r : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hr').2 hround'
  have hp : (4*(r : ℝ))^((D : ℝ)/(r : ℝ)) ≤ (2 : ℝ)^(D*L/r+1 : Nat) := by
    calc
      _ ≤ ((2 : ℝ)^L)^((D : ℝ)/(r : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase' hq
      _ = (2 : ℝ)^((L : ℝ)*((D : ℝ)/(r : ℝ))) := by
        rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),Real.rpow_natCast]
      _ ≤ (2 : ℝ)^((D*L/r+1 : Nat) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
      _ = _ := Real.rpow_natCast _ _
  have h := maskLeafCount_padded_rate E D r hE (Nat.pos_of_ne_zero hD) hr
  have h' := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact_mod_cast h'


private theorem radices_lengths (p : Prepared) (c : Nat) :
    radices (encodePrepared p,c) = (hintDomains p).map List.length := by
  have h := congrArg (List.map List.length) (radices_eq p c)
  simpa [List.map_map,Function.comp_def] using h

private theorem radix_pos (p : Prepared) (c : Nat) :
    ∀ j ∈ radices (encodePrepared p,c), 0 < j := by
  rw [radices_lengths]
  intro j hj
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
  unfold hintDomains at hd
  obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
  simp

private theorem choiceNodes_prod (ds : List Nat) (h : ∀ j ∈ ds, 0 < j) :
    choiceNodes ds ≤ (ds.length+1)*ds.prod := by
  induction ds with
  | nil => simp [choiceNodes]
  | cons d ds ih =>
    have hp : 0 < (d::ds).prod := by
      apply List.prod_pos
      exact h
    have hh := Nat.mul_le_mul_left d (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    simp only [List.prod_cons,List.length_cons,choiceNodes] at hp ⊢
    rw [show (ds.length+1+1)*(d*ds.prod) = d*((ds.length+1)*ds.prod)+d*ds.prod by ring]
    omega

private theorem domain_lengths (ds : List (List Int)) (K : Nat)
    (h : ∀ d ∈ ds, d.length ≤ K) : (ds.map List.length).prod ≤ K^ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (K^ds.length) K]
    exact Nat.mul_le_mul (h d (by simp)) (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

private theorem domains_width (p : Prepared) : (hintDomains p).length = p.blocks.length*p.keys.length := by
  simp [hintDomains,List.length_flatMap,List.map_map,Function.comp_def,List.map_const',Nat.mul_comm]

private theorem domains_packet (p : Prepared) (h : ∀ b ∈ p.blocks, b.length ≤ 2^(2*p.placement.k)) :
    (hintDomains p |>.map List.length).prod ≤ 2^(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) := by
  have hb := domain_lengths (hintDomains p) (2^(2*p.placement.k)+1) (by
    intro d hd
    unfold hintDomains at hd
    obtain ⟨b,hb,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    simpa using h b hb)
  rw [domains_width] at hb
  refine hb.trans ?_
  have hp : 2^(2*p.placement.k)+1 ≤ 2^(packetWidth p.placement.k) := by
    unfold packetWidth
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (2*p.placement.k)
    omega
  calc
    _ ≤ (2^(packetWidth p.placement.k))^(p.blocks.length*p.keys.length) := Nat.pow_le_pow_left hp _
    _ = _ := by rw [← Nat.pow_mul]; congr 1; ac_rfl

/-- Exact mixed-radix domain product bound, using the original scheduled
packet budget. The full advice vector archive is not materialized. -/
theorem scheduled_radices_prod (r N : Nat) (f : GIR.CNF.Formula) (hr : 3 ≤ r)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let p := scheduledPrepared 1 r r N f
    (radices (encodePrepared p,scheduledCap 1 r r N)).prod ≤ 2^(N/r) := by
  let p := scheduledPrepared 1 r r N f
  let k := universalK (4*r)
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  have hbudget := hs.budget (fun _ => false)
  rw [encodePreparedAdvice_length] at hbudget
  change r*(p.blocks.length*(p.keys.length*packetWidth p.placement.k)) ≤ 1*N at hbudget
  have hc : ∀ b ∈ p.blocks, b.length ≤ 2^(2*p.placement.k) := by
    intro b hb
    rw [hs.dimensions.2]
    by_cases hd : N < paddingThreshold r k
    · have he : b = [] := by simpa [p,scheduledPrepared,k,hd,directPrepared] using hb
      simp [he]
    · have hm : b ∈ copies (place r k N (f.map (List.map Prod.fst))) := by
        simpa [p,scheduledPrepared,k,hd,prepare] using hb
      have h := place_copy_capacity r k N _ (by omega) hv b hm
      rw [databaseSizeRun_eq] at h
      exact h.trans (addresses_length_bound k)
  change (radices (encodePrepared p,scheduledCap 1 r r N)).prod ≤ _
  rw [radices_lengths]
  apply (domains_packet p hc).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < r)).2
  simpa [Nat.mul_comm] using hbudget

private theorem range_map_get (xs : List α) [Inhabited α] :
    (List.range xs.length).map (fun j => xs[j]!) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map,List.getElem_range,getElem!_pos xs i hj]

private theorem clusterWidth_eq (p : Prepared) (c i j : Nat) :
    clusterWidth (encodePrepared p,c) i j = p.placement.variables.countP (fun x => x[i]! == j) := by
  unfold clusterWidth PolyTContractionRun.vars PolyTContractionRun.scheme PolyTContractionRun.scanView
  simp only [PolyTContractionRun.prepared,PolyTContractionRun.axis,PolyTContractionRun.allocated,PolyTContractionRun.decodePrepared_encode,preparedView]
  rw [← List.countP_eq_length_filter]
  calc
    _ = ((List.range p.placement.variables.length).map (fun a => p.placement.variables[a]!)).countP
        (fun x => x[i]! == j) := by rw [List.countP_map]; rfl
    _ = _ := by rw [range_map_get]

private theorem incidence_bound (r N : Nat) (f : GIR.CNF.Formula)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    (scheduledPrepared 1 r r N f).incidences.length ≤ 3*N := by
  have he := edges_bound N (f.map (List.map Prod.fst)) hv
  unfold scheduledPrepared
  dsimp only
  split
  · simp only [directPrepared,List.length_flatMap,List.length_map]
    simp only [edges,List.length_flatMap,List.length_map] at he
    have hmap {α : Type} (xs : List (List α)) :
        (xs.zipIdx.map (fun z => z.1.length)).sum = (xs.map List.length).sum := by
      exact congrArg List.sum (by simpa only [List.map_map,Function.comp_def] using congrArg (List.map List.length) (List.zipIdx_map_fst 0 xs))
    rw [hmap] at he ⊢
    simpa [List.map_map,Function.comp_def] using he
  · rw [prepared_length,place_slots,List.length_map,List.length_zipIdx]
    exact he

private theorem maskLeafCount_le_pow (n cap : Nat) : maskLeafCount n cap ≤ 2^n := by
  induction n generalizing cap with
  | zero => simp [maskLeafCount]
  | succ n ih =>
    simp only [maskLeafCount,Nat.pow_succ]
    have h₁ := ih cap
    have h₂ := ih (cap-1)
    split <;> omega

#print axioms scheduled_radices_prod
#print axioms clusterWidth_eq
#print axioms incidence_bound

private theorem list_length_le_size (xs : List Nat) : xs.length ≤ size xs := by
  induction xs with
  | nil => simp [size_list]
  | cons a xs ih =>
    simp only [size_list,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

/-- Assemble physical charges from one shared dimension allowance. -/
private theorem physical_of_bounds (q : PreparedOutput) (B : Nat)
    (hw : width q ≤ B) (hg : colorCount q ≤ B) (hi : incidences q ≤ B)
    (hc : q.2 ≤ B) (hm : maskVisits q ≤ B)
    (ha : adviceVisits q ≤ (size (radices q)+1)*B)
    (haxis : ∀ i < width q, cells q.2 i ≤ B ∧ ∀ j < colorCount q,
      clusterWidth q i j ≤ B ∧ 2*maskNodeCount (clusterWidth q i j) (clusterWidth q i j) ≤ B) :
    PhysicalDimensions q ((size q+size (radices q)+7)*(B+1)) := by
  have hBE : B ≤ (size q+size (radices q)+7)*(B+1) := (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ (by omega))
  constructor
  · rw [Nat.mul_add,Nat.mul_one]
    have hh : (size (radices q)+1)*B+5*B ≤ (size q+size (radices q)+7)*B := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · intro i hi'
    obtain ⟨hd,hcl⟩ := haxis i (List.mem_range.mp hi')
    refine ⟨hd.trans hBE,?_⟩
    intro j hj
    exact ⟨(hcl j (List.mem_range.mp hj)).1.trans hBE,(hcl j (List.mem_range.mp hj)).2.trans hBE⟩

private theorem adviceVisits_bound (q : PreparedOutput) (t J : Nat) (hJ : 1 ≤ J) (ht : t ≤ J)
    (hpos : ∀ j ∈ radices q, 0 < j) (hp : (radices q).prod ≤ 2^t) :
    adviceVisits q ≤ (size (radices q)+1)*2^(4*J) := by
  have hadv := choiceNodes_prod (radices q) hpos
  unfold adviceVisits
  calc
    _ ≤ 2*((radices q).length+1)*(radices q).prod := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hadv
    _ ≤ 2*(size (radices q)+1)*2^t :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right (list_length_le_size _) 1)) hp
    _ = (size (radices q)+1)*2^(t+1) := by rw [Nat.pow_succ]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem maskVisits_bound (q : PreparedOutput) (N r J : Nat) (hJ : 1 ≤ J)
    (he : incidences q ≤ 3*N) (hSmall : 3*N+2 ≤ 2^J)
    (hLeaf : maskLeafCount (incidences q) q.2 ≤ (3*N/r+1)*2^J) : maskVisits q ≤ 2^(4*J) := by
  unfold maskVisits
  have h1 := maskNodeCount_le (incidences q) q.2
  have h3 : incidences q+1 ≤ 2^J := (by omega : incidences q+1 ≤ 3*N+2).trans hSmall
  have h4 : 3*N/r+1 ≤ 2^J := (Nat.add_le_add_right (Nat.div_le_self (3*N) r) 1).trans ((by omega : 3*N+1 ≤ 3*N+2).trans hSmall)
  calc
    _ ≤ 2*((incidences q+1)*((3*N/r+1)*2^J)) := Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ hLeaf))
    _ ≤ 2*(2^J*(2^J*2^J)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 (Nat.le_refl _)))
    _ = 2^(J+J+J+1) := by simp only [Nat.pow_add,Nat.pow_one]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem clusterVisits_bound (w J : Nat) (hJ : 1 ≤ J) (hw : w ≤ J) :
    2*maskNodeCount w w ≤ 2^(4*J) := by
  have hclpow : 2^w ≤ 2^J := Nat.pow_le_pow_right (by decide) hw
  have hclp : w+1 ≤ 2^J := (Nat.succ_le_of_lt (Nat.lt_two_pow_self : w < 2^w)).trans hclpow
  calc
    _ ≤ 2*((w+1)*2^w) := Nat.mul_le_mul_left _ ((maskNodeCount_le _ _).trans (Nat.mul_le_mul_left _ (maskLeafCount_le_pow _ _)))
    _ ≤ 2*(2^J*2^J) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hclp hclpow)
    _ = 2^(J+J+1) := by simp only [Nat.pow_add,Nat.pow_one]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem physical_of_schedule_bounds (q : PreparedOutput) (C n N : Nat)
    (hN : N ≤ C*(scheduleScale n)^4*n)
    (hw : width q = 2*scheduleWidth n) (hg : colorCount q = scheduleRate n)
    (he : incidences q ≤ 3*N) (hc : q.2 ≤ 3*N)
    (hpos : ∀ j ∈ radices q, 0 < j) (hprod : (radices q).prod ≤ 2^(N/scheduleRate n))
    (hLeaf : maskLeafCount (incidences q) q.2 ≤ (3*N/scheduleRate n+1)*2^(principal C n))
    (hCluster : ∀ i < width q, ∀ j < colorCount q,
      clusterWidth q i j ≤ N/scheduleRate n+schemeSlack (scheduleRate n) (scheduleWidth n)) :
    PhysicalDimensions q ((size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1)) := by
  let J := structuralExponent C n
  let B := 2^(4*J)
  obtain ⟨hNpow,hwPow,hrPow,hD⟩ := support_bounds C n N hN
  have hP := principal_bounds C n N hN
  have hPJ : principal C n ≤ J := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hJ : 1 ≤ J := (principal_pos C n).trans_le hPJ
  have hE : supportExponent C n ≤ J := Nat.le_add_left _ _
  have hPow : 2^(supportExponent C n) ≤ B := Nat.pow_le_pow_right (by decide) (hE.trans (Nat.le_mul_of_pos_left J (by decide)))
  have hSmall : 3*N+2 ≤ 2^J := hNpow.trans (Nat.pow_le_pow_right (by decide) hE)
  have h2 : 2^J ≤ B := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left J (by decide))
  have hMaskLeaf : maskLeafCount (incidences q) q.2 ≤ (3*N/scheduleRate n+1)*2^J :=
    hLeaf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hPJ))
  have hWidth : width q ≤ B := by rw [hw]; exact hwPow.trans hPow
  have hColor : colorCount q ≤ B := by rw [hg]; exact hrPow.trans hPow
  have hInc : incidences q ≤ B := (he.trans (Nat.le_add_right _ _)).trans (hSmall.trans h2)
  have hCap : q.2 ≤ B := hc.trans ((Nat.le_add_right _ _).trans (hSmall.trans h2))
  change PhysicalDimensions q ((size q+size (radices q)+7)*(B+1))
  refine physical_of_bounds q B hWidth hColor hInc hCap (maskVisits_bound q N (scheduleRate n) J hJ he hSmall hMaskLeaf)
    (adviceVisits_bound q (N/scheduleRate n) J hJ (hP.1.trans hPJ) hpos hprod) ?_
  intro i hi
  have hi' : i < 2*scheduleWidth n := by simpa only [hw] using hi
  refine ⟨(hD q.2 hc i hi').trans hPow,?_⟩
  intro j hj
  have hcl : clusterWidth q i j ≤ J :=
    (hCluster i hi j hj).trans ((Nat.add_le_add hP.1 (scheduledSlack_le n)).trans (Nat.le_add_right _ _))
  exact ⟨hcl.trans ((Nat.le_of_lt Nat.lt_two_pow_self).trans h2), clusterVisits_bound _ J hJ hcl⟩

private theorem scheduled_width_color (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let q := (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N)
    width q = 2*universalK (4*r) ∧ colorCount q = r := by
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  exact ⟨congrArg (2*·) hs.dimensions.2,hs.dimensions.1⟩

private theorem scheduled_incidence_bound (r N : Nat) (f : GIR.CNF.Formula)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    incidences (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N) ≤ 3*N := by
  change ((scheduledPrepared 1 r r N f).incidences.map PolyTIncidenceProduction.encodeIncidence).length ≤ _
  rw [List.length_map]
  exact incidence_bound r N f hv

private theorem scheduled_cap_bound (r N : Nat) : scheduledCap 1 r r N ≤ 3*N := by
  unfold scheduledCap
  split
  · omega
  · simpa only [Nat.mul_one] using Nat.div_le_self (3*N) r

private theorem scheduled_mask_bound (C n N : Nat) (f : GIR.CNF.Formula)
    (hN : N ≤ C*(scheduleScale n)^4*n)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let r := scheduleRate n
    let q := (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N)
    maskLeafCount (incidences q) q.2 ≤ (3*N/r+1)*2^(principal C n) := by
  let r := scheduleRate n
  let e := incidences (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N)
  have he : e ≤ 3*N := scheduled_incidence_bound r N f hv
  change maskLeafCount e (scheduledCap 1 r r N) ≤ _
  have hr : 0 < r := (by decide : 0 < 3).trans_le (scheduleRate_ge n)
  unfold scheduledCap
  split
  · rw [maskLeafCount_zero_cap]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · simp only [Nat.mul_one]
    exact (maskLeafCount_integer_rate e (3*N) r (logFactor n) he hr (logFactor_base n)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (principal_bounds C n N hN).2))

private theorem scheduled_cluster_bound (r N : Nat) (f : GIR.CNF.Formula)
    (hr : 3 ≤ r) (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let q := (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N)
    ∀ i < width q, ∀ j < colorCount q, clusterWidth q i j ≤ N/r+schemeSlack r (universalK (4*r)) := by
  let p := scheduledPrepared 1 r r N f
  let c := scheduledCap 1 r r N
  let q : PreparedOutput := (encodePrepared p,c)
  have hs := scheduled_scheme 1 r r N f (by decide) (by omega) (by omega) hv
  obtain ⟨hw,hg⟩ := scheduled_width_color r N f hr hv
  change ∀ i < width q, ∀ j < colorCount q, clusterWidth q i j ≤ N/r+schemeSlack r (universalK (4*r))
  intro i hi j hj
  change i < width q at hi
  change j < colorCount q at hj
  rw [hw] at hi
  rw [hg] at hj
  change clusterWidth q i j ≤ _
  rw [clusterWidth_eq p c i j]
  exact hs.balanced i hi j hj

/-- The actual scheduled object, not a hypothetical scheme, satisfies
all the numerical dimensions of the compiled prepared counter. -/
theorem scheduled_physical_dimensions (C n N : Nat) (f : GIR.CNF.Formula)
    (hN : N ≤ C*(scheduleScale n)^4*n)
    (hv : validGraph N (f.map (List.map Prod.fst)) = true) :
    let r := scheduleRate n
    let q := (encodePrepared (scheduledPrepared 1 r r N f),scheduledCap 1 r r N)
    PhysicalDimensions q ((size q+size (radices q)+7)*(2^(4*structuralExponent C n)+1)) := by
  let r := scheduleRate n
  let p := scheduledPrepared 1 r r N f
  let c := scheduledCap 1 r r N
  let q : PreparedOutput := (encodePrepared p,c)
  have hr := scheduleRate_ge n
  obtain ⟨hw,hg⟩ := scheduled_width_color r N f hr hv
  exact physical_of_schedule_bounds q C n N hN hw hg (scheduled_incidence_bound r N f hv)
    (scheduled_cap_bound r N) (radix_pos p c) (scheduled_radices_prod r N f hr hv)
    (scheduled_mask_bound C n N f hN hv) (scheduled_cluster_bound r N f hr hv)

#print axioms scheduled_physical_dimensions
end GIR.Complexity.PolyTDenseTraversal
