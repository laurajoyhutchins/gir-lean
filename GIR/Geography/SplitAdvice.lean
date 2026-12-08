import GIR.Geography.AdviceEnumeration
import GIR.Geography.PreparedRetrieval
import GIR.Foundations.IndexedBlocks

open GIR.Scheme

/-! Concrete advice witnesses and completeness of the actual local checks.
These laws concern the executable hintVector, hintDomains, unpack and
localChecks, including zero-width advice. -/
namespace GIR.Counting
open GIR.RobustRetrieval GIR.Embedding

private theorem filter_split_length (b : List Slot) (q side : Slot → Bool) :
    (b.filter (fun t => !side t && q t)).length +
      (b.filter (fun t => side t && q t)).length = (b.filter q).length := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    cases hs : side t <;> cases hq : q t <;>
      simp [List.filter_cons, hs, hq] at * <;> omega

/-- The two actual side hints add to the unsplit hint, coordinatewise. -/
theorem hintVector_split (keys : List Mask) (b : List Slot)
    (x : Nat → Bool) (axis : Nat) :
    List.zipWith (·+·) (hintVector keys b x (fun t => !t.mask[axis]!))
      (hintVector keys b x (fun t => t.mask[axis]!)) =
      hintVector keys b x (fun _ => true) := by
  induction keys with
  | nil => rfl
  | cons u keys ih =>
    have h := filter_split_length b (fun t => disjoint u t.mask && x t.edge.2)
      (fun t => t.mask[axis]!)
    have he : ((b.filter (fun t => !t.mask[axis]! && disjoint u t.mask && x t.edge.2)).length : Int) +
        ((b.filter (fun t => t.mask[axis]! && disjoint u t.mask && x t.edge.2)).length : Int) =
        ((b.filter (fun t => disjoint u t.mask && x t.edge.2)).length : Int) := by
      have h' : ((b.filter (fun t => !t.mask[axis]! && (disjoint u t.mask && x t.edge.2))).length : Int) +
        ((b.filter (fun t => t.mask[axis]! && (disjoint u t.mask && x t.edge.2))).length : Int) =
        ((b.filter (fun t => disjoint u t.mask && x t.edge.2)).length : Int) := by omega
      simpa only [Bool.and_assoc] using h'
    simp only [hintVector, List.map_cons, List.zipWith_cons_cons, Bool.true_and]
    rw [he]
    exact congrArg (List.cons _) ih

/-- The canonical left partial advice, in the same occupied-block order as
the executable flat advice domain. -/
def partialAdvice (p : Prepared) (axis : Nat) (x : Nat → Bool) : Hints :=
  p.blocks.map fun b => hintVector p.keys b x (fun t => !t.mask[axis]!)

private theorem advice_mem_append (ds es : List (List Int)) (a b : List Int)
    (ha : a ∈ adviceVectors ds) (hb : b ∈ adviceVectors es) :
    a ++ b ∈ adviceVectors (ds ++ es) := by
  induction ds generalizing a with
  | nil =>
    have h : a = [] := by simpa [adviceVectors] using ha
    subst a
    exact hb
  | cons d ds ih =>
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp (show a ∈
      d.flatMap (fun v => (adviceVectors ds).map (v :: ·)) from ha)
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
    change v :: (tail ++ b) ∈ d.flatMap (fun v => (adviceVectors (ds ++ es)).map (v :: ·))
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨tail ++ b,ih tail ht,rfl⟩⟩

theorem hintVector_in_domain (keys : List Mask) (b : List Slot)
    (x : Nat → Bool) (side : Slot → Bool) :
    hintVector keys b x side ∈ adviceVectors
      (keys.map fun _ => (List.range (b.length+1)).map Int.ofNat) := by
  induction keys with
  | nil => simp [hintVector, adviceVectors]
  | cons u keys ih =>
    let n := (b.filter fun t => side t && disjoint u t.mask && x t.edge.2).length
    change (n : Int) :: hintVector keys b x side ∈
      ((List.range (b.length+1)).map Int.ofNat).flatMap
        (fun v => (adviceVectors (keys.map fun _ => (List.range (b.length+1)).map Int.ofNat)).map (v :: ·))
    have hn : n < b.length + 1 :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    exact List.mem_flatMap.mpr ⟨(n : Int),List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩,
      List.mem_map.mpr ⟨_,ih,rfl⟩⟩

/-- Every actual full or split hint vector is represented by a legal flat
enumeration candidate. No bound on the number of occupied blocks is needed. -/
theorem flattened_hints_in_domain (keys : List Mask) (bs : List (List Slot))
    (x : Nat → Bool) (side : Slot → Bool) :
    (bs.map fun b => hintVector keys b x side).flatten ∈
      adviceVectors (bs.flatMap fun b => keys.map fun _ =>
        (List.range (b.length+1)).map Int.ofNat) := by
  induction bs with
  | nil => simp [adviceVectors]
  | cons b bs ih =>
    simp only [List.map_cons,List.flatten_cons,List.flatMap_cons]
    exact advice_mem_append _ _ _ _ (hintVector_in_domain keys b x side) ih

private theorem take_prefix (a b : List Int) : (a ++ b).take a.length = a := by
  induction a with
  | nil => rfl
  | cons v a ih => simp [List.take, ih]

private theorem drop_prefix (a b : List Int) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => rfl
  | cons v a ih => simpa [List.drop] using ih

theorem unpack_hints_flatten (keys : List Mask) (bs : List (List Slot))
    (x : Nat → Bool) (side : Slot → Bool) :
    unpack keys.length bs.length (bs.map fun b => hintVector keys b x side).flatten =
      bs.map fun b => hintVector keys b x side := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons,List.map_cons,List.flatten_cons,unpack]
    have hw : (hintVector keys b x side).length = keys.length := by simp [hintVector]
    rw [← hw, take_prefix, drop_prefix, hw, ih]

theorem full_advice_witness (p : Prepared) (x : Nat → Bool) :
    ∃ eta ∈ adviceVectors (preparedView p).domains,
      (preparedView p).unpack eta = (preparedView p).advice x := by
  refine ⟨(preparedAdvice p x).flatten,?_,?_⟩
  · exact flattened_hints_in_domain p.keys p.blocks x (fun _ => true)
  · exact unpack_hints_flatten p.keys p.blocks x (fun _ => true)

theorem partial_advice_witness (p : Prepared) (axis : Nat) (x : Nat → Bool) :
    ∃ gamma ∈ adviceVectors (preparedView p).domains,
      (preparedView p).unpack gamma = partialAdvice p axis x := by
  refine ⟨(partialAdvice p axis x).flatten,?_,?_⟩
  · exact flattened_hints_in_domain p.keys p.blocks x (fun t => !t.mask[axis]!)
  · exact unpack_hints_flatten p.keys p.blocks x (fun t => !t.mask[axis]!)

/-- The canonical full/partial advice pair passes every local check on
the global assignment, regardless of the geographic placement. -/
theorem canonical_split_checks (p : Prepared) (axis color : Nat) (x : Nat → Bool) :
    localChecks p (preparedAdvice p x) (partialAdvice p axis x) axis color x = true := by
  unfold localChecks
  apply List.all_eq_true.mpr
  intro z hz
  have he := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun b => hintVector p.keys b x (fun _ => true)) z hz).2.2
  have hg := (GIR.IndexedBlocks.map_get_of_mem_zipIdx p.blocks
    (fun b => hintVector p.keys b x (fun t => !t.mask[axis]!)) z hz).2.2
  rcases z with ⟨b,i⟩
  cases hb : b.head? with
  | none => simp [hb]
  | some s =>
    simp only [preparedAdvice,partialAdvice] at *
    simp only [hb,he,hg,hintVector_split,BEq.rfl,Bool.or_true,Bool.and_self]

/-- Concrete completeness, plus full-advice uniqueness on the legal domain.
Soundness and split uniqueness require the converse of the checks. -/
theorem concrete_full_advice_unique (p : Prepared) (x : Nat → Bool) :
    ∃ eta ∈ adviceVectors (preparedView p).domains,
      (preparedView p).unpack eta = (preparedView p).advice x ∧
      ∀ other ∈ adviceVectors (preparedView p).domains,
        (preparedView p).unpack other = (preparedView p).advice x → other = eta := by
  obtain ⟨eta,he,hd⟩ := full_advice_witness p x
  exact ⟨eta,he,hd,fun other ho h => prepared_unpack_injective p other eta ho he (h.trans hd.symm)⟩

theorem concrete_split_exists (p : Prepared) (axis : Nat) (x : Nat → Bool)
    (eta : List Int) (he : (preparedView p).unpack eta = (preparedView p).advice x) :
    ∃ gamma ∈ adviceVectors (preparedView p).domains,
      checksAll (preparedView p) ((preparedView p).unpack eta)
        ((preparedView p).unpack gamma) axis x = true := by
  obtain ⟨gamma,hg,hd⟩ := partial_advice_witness p axis x
  refine ⟨gamma,hg,?_⟩
  rw [he,hd]
  unfold checksAll
  apply List.all_eq_true.mpr
  intro color _
  exact canonical_split_checks p axis color x

#print axioms hintVector_split
#print axioms hintVector_in_domain
#print axioms flattened_hints_in_domain
#print axioms unpack_hints_flatten
#print axioms full_advice_witness
#print axioms partial_advice_witness
#print axioms canonical_split_checks
#print axioms concrete_full_advice_unique
#print axioms concrete_split_exists

end GIR.Counting
