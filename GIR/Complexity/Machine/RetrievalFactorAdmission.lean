import GIR.Complexity.Machine.RetrievalFactorProducer
import GIR.Complexity.Geography.EnumeratedAdviceBounds
import GIR.Complexity.Polynomial.PolynomialSupportBounds

/-! Admission of the physical factor producer BEFORE cancellation.
Bounding only the final sparse polynomial cannot justify the raw
collision accumulator or the advice buckets. All visits, including
duplicate keys and opposite signed contributions, are charged. -/
namespace GIR.Complexity.RetrievalFactorProducer
open GIR.Algebra GIR.Geography GIR.Scheme GIR.RobustRetrieval
open RetrievalCandidateTraversal (Candidate candidates term admitted preparedWordBound emissionCost)
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse
open BitProgram StructuredCalls ProgramEncoding
set_option maxHeartbeats 1000000

private theorem sum_bound {A : Type} (xs : List A) (f : A → Nat) (M : Nat)
    (h : ∀ a ∈ xs, f a ≤ M) : (xs.map f).sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- Every emitted record retains the precise coefficient and mismatch
vector of one candidate. This does not assert uniqueness of its key. -/
theorem term_origin (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (entries : List Candidate) (z : Exponent × Int)
    (hz : z ∈ entries.filterMap (term s d xs axis remote x)) :
    ∃ t ∈ entries, z = (mismatches xs t.address,GIR.Linear.coefficient s t.mask d) := by
  obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hz
  refine ⟨t,ht,?_⟩
  unfold term at he
  dsimp only at he
  split at he
  · contradiction
  · split at he
    · exact (Option.some.inj he).symm
    · contradiction

theorem mismatch_coordinate_bound (xs ys : List Nat) (e : Nat)
    (he : e ∈ mismatches xs ys) : e ≤ 1 := by
  induction xs generalizing ys with
  | nil => simp [mismatches] at he
  | cons a xs ih =>
    cases ys with
    | nil => simp [mismatches] at he
    | cons b ys =>
      simp only [mismatches,List.zipWith_cons_cons,List.mem_cons] at he
      rcases he with h | h
      · rw [h]
        split <;> decide
      · exact ih ys h

theorem raw_keys (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (entries : List Candidate)
    (hw : ∀ t ∈ entries, t.address.length = xs.length) :
    KeysWithin (BoundedKey xs.length 1) (entries.filterMap (term s d xs axis remote x)) := by
  intro e he
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  obtain ⟨t,ht,rfl⟩ := term_origin s d xs axis remote x entries z hz
  exact ⟨mismatches_length xs t.address (hw t ht).symm,
    fun j hj => mismatch_coordinate_bound xs t.address j hj⟩

/-- Raw coefficient mass, not the mass after add has merged collisions. -/
theorem raw_mass (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (remote : Bool) (x : Nat → Bool) (entries : List Candidate) :
    coefficientMass (entries.filterMap (term s d xs axis remote x)) ≤
      entries.length*2^(weight s-1) := by
  let q := entries.filterMap (term s d xs axis remote x)
  have h : ∀ z ∈ q, z.2.natAbs ≤ 2^(weight s-1) := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := term_origin s d xs axis remote x entries z hz
    exact GIR.Linear.coefficient_abs_le_weight s t.mask d
  have hm := sum_bound q (fun z => z.2.natAbs) (2^(weight s-1)) h
  have hl : q.length ≤ entries.length := List.length_filterMap_le _ _
  rw [coefficientMass_eq_sum_natAbs]
  exact hm.trans (Nat.mul_le_mul_right _ hl)

/-- The signed advice buckets scan the entire transmitted table, even
though only submasks can contribute. Charge every serialized entry. -/
theorem advice_table_mass (s : Mask) (d : Nat) (vs : List Int) (M : Nat)
    (hv : ∀ z ∈ vs, z.natAbs ≤ M) :
    AdviceConstant.mass ((hintKeys s.length d).zip vs) ≤
      (hintKeys s.length d).length*M := by
  let ks := hintKeys s.length d
  let es := ks.zip vs
  have h : ∀ e ∈ es, e.2.natAbs ≤ M := by
    intro e he
    exact hv _ (List.of_mem_zip he).2
  have hm := sum_bound es (fun z => z.2.natAbs) M h
  have hl : es.length ≤ ks.length := by simp [es]
  exact hm.trans (Nat.mul_le_mul_right _ hl)

private theorem words_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem hint_count_le (n d : Nat) : (hintKeys n d).length ≤ 2^n := by
  unfold hintKeys
  rw [← words_count]
  exact List.length_filter_le _ _

/-- One common arithmetic bit budget pays for the complete advice table
and the unmerged factor, uniformly for all admitted advice assignments.
The raw factor alone has the tighter 3k+1 budget. -/
theorem placed_raw_admission (k W d : Nat) (s : Mask) (xs : List Nat)
    (axis : Nat) (remote : Bool) (x : Nat → Bool) (entries : List Candidate)
    (vs : List Int) (hs : s.length = 2*k) (hweight : weight s = k)
    (hw : xs.length = W)
    (haddr : ∀ t ∈ entries, t.address.length = W)
    (hcount : entries.length ≤ 2^(2*k))
    (hvs : ∀ z ∈ vs, z.natAbs ≤ 2^(2*k)) :
    let z := GIR.Linear.constant s d (lookup (hintKeys s.length d) vs)
    let p := scalar W (if remote then 0 else z)
    let q := entries.filterMap (term s d xs axis remote x)
    KeysWithin (BoundedKey W 1) p ∧ (keys p).Nodup ∧
    KeysWithin (BoundedKey W 1) q ∧
    coefficientMass p + coefficientMass q ≤ 2^(3*k+1) ∧
    AdviceConstant.mass ((hintKeys s.length d).zip vs) ≤ 2^(4*k) := by
  dsimp only
  refine ⟨scalar_support W 1 _,scalar_keys_nodup W _,?_,?_,?_⟩
  · rw [← hw]
    exact raw_keys s d xs axis remote x entries (fun t ht => (haddr t ht).trans hw.symm)
  · have hc := retrievalConstant_abs_le_weight s d (hintKeys s.length d) vs
      (2^(2*k)) hvs
    have hq := raw_mass s d xs axis remote x entries
    rw [hweight] at hc hq
    have hp : coefficientMass (scalar W (if remote then 0 else
        GIR.Linear.constant s d (lookup (hintKeys s.length d) vs))) ≤ 2^k*2^(2*k) := by
      rw [coefficientMass_scalar]
      cases remote <;> simp_all
    exact (Nat.add_le_add hp hq).trans
      (weighted_linear_budget k (2^(2*k)) entries.length (Nat.le_refl _) hcount)
  · have h := advice_table_mass s d vs (2^(2*k)) hvs
    have hl := hint_count_le s.length d
    rw [hs] at hl
    calc
      _ ≤ (hintKeys s.length d).length*2^(2*k) := h
      _ ≤ 2^(2*k)*2^(2*k) := Nat.mul_le_mul_right _ hl
      _ = 2^(4*k) := by rw [← Nat.pow_add]; congr 1; omega

/-- A safe scratch envelope is the sum of all visit-local requirements.
It is an explicit finite input expression, not a postulated bound on the
machine. A later schedule theorem may replace it by a smaller uniform
maximum or parameter-only upper bound. -/
def scratchEnvelope (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (entries : List Candidate) : Nat :=
  (entries.map fun t => preparedWordBound s d xs axis t+emissionCost s d xs axis t).sum

private theorem member_sum_le (xs : List Nat) (v : Nat) (hv : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · have h := ih hv
      simp only [List.sum_cons]
      omega

theorem scratch_admission (s : Mask) (d : Nat) (xs : List Nat) (axis : Nat)
    (assignment : List Bool) (entries : List Candidate)
    (h : ∀ t ∈ entries, t.varId < assignment.length ∧
      s.length = t.mask.length ∧ xs.length = t.address.length ∧
      axis < (PhysicalRetrievalFactor.mismatchBits xs t.address).length) :
    ∀ t ∈ entries, admitted (scratchEnvelope s d xs axis entries) s d xs axis assignment t := by
  intro t ht
  obtain ⟨hi,hm,ha,haxis⟩ := h t ht
  refine ⟨hi,hm,ha,haxis,?_⟩
  exact member_sum_le _ _ (List.mem_map.mpr ⟨t,ht,rfl⟩)

/-- The actual occupied-copy candidate domain supplies index admission,
mask width, and both address widths from the existing placement theorem.
No assumption about which coefficients will be zero is needed. -/
theorem placed_candidate_geometry (g k n d axis : Nat) (rows : List (List Nat))
    (hg : 0 < g) (hv : validGraph n rows = true) (ha : axis < 2*k)
    (b : List Slot) (hb : b ∈ copies (place g k n rows))
    (s : Slot) (hs : s ∈ b) (assignment : List Bool) (hx : assignment.length = n) :
    let p := place g k n rows
    let xs := p.predicates[s.edge.1]!
    let es := candidates p b
    s.mask.length = 2*k ∧ weight s.mask = k ∧ xs.length = 2*k ∧
      (∀ t ∈ es, t.address.length = 2*k) ∧
      es.length ≤ 2^(2*k) ∧
      (∀ t ∈ es, admitted (scratchEnvelope s.mask d xs axis es)
        s.mask d xs axis assignment t) := by
  let p := place g k n rows
  let xs := p.predicates[s.edge.1]!
  let es := candidates p b
  have hslot (t : Slot) (ht : t ∈ b) : t ∈ p.slots :=
    (copies_cover_slot p t).mpr ⟨b,hb,ht⟩
  have hedge (t : Slot) (ht : t ∈ b) : t.edge ∈ edges rows := by
    rw [← place_edges g k n rows]
    exact List.mem_map.mpr ⟨t,hslot t ht,rfl⟩
  have hmask (t : Slot) (ht : t ∈ b) : t.mask.length = 2*k ∧ weight t.mask = k :=
    (mem_addresses k t.mask).mp (place_mask_mem g k n rows t (hslot t ht))
  have hswidth : xs.length = 2*k :=
    (pair_valid g (2*k) n rows hg hv s.edge (hedge s hs)).2.1
  have htwidth (t : Slot) (ht : t ∈ b) : p.variables[t.edge.2]!.length = 2*k :=
    (pair_valid g (2*k) n rows hg hv t.edge (hedge t ht)).1.1
  have hcapacity := place_copy_capacity g k n rows hg hv b hb
  rw [databaseSizeRun_eq] at hcapacity
  refine ⟨(hmask s hs).1,(hmask s hs).2,hswidth,?_,?_,?_⟩
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact htwidth u hu
  · change (b.map _).length ≤ _
    rw [List.length_map]
    exact hcapacity.trans (addresses_length_bound k)
  · apply scratch_admission
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    refine ⟨?_,(hmask s hs).1.trans (hmask u hu).1.symm,
      hswidth.trans (htwidth u hu).symm,?_⟩
    · rw [hx]
      exact (edge_indices n rows hv u.edge (hedge u hu)).2
    · change axis < (PhysicalRetrievalFactor.mismatchBits xs p.variables[u.edge.2]!).length
      rw [← show (mismatches xs p.variables[u.edge.2]!).length =
        (PhysicalRetrievalFactor.mismatchBits xs p.variables[u.edge.2]!).length from by
        rw [← PhysicalRetrievalFactor.mismatch_degree,List.length_map]]
      rw [mismatches_length _ _ (hswidth.trans (htwidth u hu).symm),hswidth]
      exact ha


/-- Every indexed row of the exact fixed-width advice decoder has the
transmitted key width. Empty rows are permitted when the width is zero. -/
theorem unpack_row_width (W N j : Nat) (eta : List Int)
    (hlen : eta.length = N*W) (hj : j < N) :
    ((unpack W N eta)[j]!).length = W := by
  induction N generalizing j eta with
  | zero => omega
  | succ N ih =>
    have htake : (eta.take W).length = W := by
      rw [List.length_take,hlen,Nat.succ_mul]
      omega
    have hdrop : (eta.drop W).length = N*W := by
      rw [List.length_drop,hlen,Nat.succ_mul]
      omega
    cases j with
    | zero => simpa [unpack] using htake
    | succ j =>
      have hh := ih j (eta.drop W) hdrop (by omega)
      simpa [unpack] using hh

/-- The structural incidence and advice premises of the physical factor
producer are supplied by the actual placement and advice enumeration.
This concerns the geographic branch; directPrepared has a different
construction and is not silently included in this statement. -/
theorem placed_incidence_admission (g k n d axis : Nat) (f : GIR.CNF.Formula)
    (hg : 0 < g) (hv : validGraph n (f.map (List.map Prod.fst)) = true)
    (ha : axis < 2*k) (assignment : List Bool) (hx : assignment.length = n)
    (eta : List Int)
    (he : eta ∈ adviceVectors
      (hintDomains (prepare (place g k n (f.map (List.map Prod.fst))) d f)))
    (i : Incidence)
    (hi : i ∈ (prepare (place g k n (f.map (List.map Prod.fst))) d f).incidences) :
    let p := place g k n (f.map (List.map Prod.fst))
    let prep := prepare p d f
    let hints := unpack prep.keys.length prep.blocks.length eta
    ∃ b ∈ copies p, ∃ s ∈ b,
      let xs := p.predicates[s.edge.1]!
      let es := candidates p b
      let vs := hints[i.copy]!
      i.mask = s.mask ∧ i.terms = occupiedTerms p d b s ∧
      prep.keys = hintKeys s.mask.length d ∧
      (hintKeys s.mask.length d).length = vs.length ∧
      (∀ v ∈ vs, v.natAbs ≤ 2^(2*k)) ∧
      (∀ t ∈ es, admitted (scratchEnvelope s.mask d xs axis es)
        s.mask d xs axis assignment t) ∧
      (∀ remote : Bool,
        let z := GIR.Linear.constant s.mask d (lookup (hintKeys s.mask.length d) vs)
        let a := scalar (2*k) (if remote then 0 else z)
        let q := es.filterMap (term s.mask d xs axis remote (fun j => assignment[j]!))
        KeysWithin (BoundedKey (2*k) 1) a ∧ (keys a).Nodup ∧
        KeysWithin (BoundedKey (2*k) 1) q ∧
        coefficientMass a+coefficientMass q ≤ 2^(4*k+1) ∧
        AdviceConstant.mass ((hintKeys s.mask.length d).zip vs) ≤ 2^(4*k+1) ∧
        add a q = linearPart prep hints axis remote i (fun j => assignment[j]!)) := by
  let p := place g k n (f.map (List.map Prod.fst))
  let prep := prepare p d f
  let hints := unpack prep.keys.length prep.blocks.length eta
  change i ∈ (copies p).zipIdx.flatMap
    (fun z => z.1.map (preparedSlot p d f z.2 z.1)) at hi
  obtain ⟨b,hb,j,hj,s,hs,hir,_⟩ := GIR.IndexedBlocks.flatMap_origin
    (copies p) (preparedSlot p d f) (fun _ => (0 : Nat)) i hi
  have hcopy : i.copy = j := by rw [hir]; rfl
  have hmask : i.mask = s.mask := by rw [hir]; rfl
  have hterms : i.terms = occupiedTerms p d b s := by rw [hir]; rfl
  obtain ⟨hswidth,hsweight,hxs,haddr,hcount,hadm⟩ :=
    placed_candidate_geometry g k n d axis (f.map (List.map Prod.fst))
      hg hv ha b hb s hs assignment hx
  have hkeys : prep.keys = hintKeys s.mask.length d := by
    change hintKeys (2*k) d = _
    rw [hswidth]
  have hlen : eta.length = prep.blocks.length*prep.keys.length := by
    rw [adviceVectors_width _ _ he,hintDomains_width]
  have hrow : (hints[i.copy]!).length = prep.keys.length :=
    unpack_row_width prep.keys.length prep.blocks.length i.copy eta hlen
      (by rw [hcopy]; exact hj)
  have hvs : ∀ v ∈ hints[i.copy]!, v.natAbs ≤ 2^(2*k) :=
    enumerated_advice_row_bound prep eta he (2^(2*k)) i.copy
      (place_hintDomains_capacity g k n d f hg hv)
  refine ⟨b,hb,s,hs,hmask,hterms,hkeys,?_,hvs,hadm,?_⟩
  · rw [← hkeys,hrow]
  · intro remote
    obtain ⟨hp,hn,hq,hm,hadvice⟩ :=
      placed_raw_admission k (2*k) d s.mask p.predicates[s.edge.1]! axis remote
        (fun j => assignment[j]!) (candidates p b) hints[i.copy]!
        hswidth hsweight hxs haddr hcount hvs
    refine ⟨hp,hn,hq,?_,?_,?_⟩
    · exact hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact hadvice.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact prepared_factor_value prep hints axis remote i assignment s b hmask hterms hkeys

#print axioms unpack_row_width
#print axioms placed_incidence_admission


/-- Bounds use physical binary coordinate widths rather than numerical
color magnitudes or the size of the growing output accumulator. -/
def keyBound (W H : Nat) := 1+(2*H+2)*W

def emissionBound (W H : Nat) :=
  60*(W*H)+52*W+2700*(W+2)^3+21*W+4*W+
    8*(2*(W+1)+4*W+3)+56

def uniformScratch (W H d : Nat) :=
  3*W+d+2*keyBound W H+emissionBound W H

theorem visit_uniform_bounds (W H d axis : Nat) (s : Mask) (xs : List Nat)
    (t : Candidate) (hs : s.length = W) (ht : t.mask.length = W)
    (hx : xs.length = W) (hy : t.address.length = W) (ha : axis < W)
    (hxb : ∀ j ∈ xs, (binaryNat j).length ≤ H)
    (hyb : ∀ j ∈ t.address, (binaryNat j).length ≤ H) :
    emissionCost s d xs axis t ≤ emissionBound W H ∧
      preparedWordBound s d xs axis t+emissionCost s d xs axis t ≤ uniformScratch W H d := by
  have hkx := InsertionKeyMachine.keyPayload_length xs H hxb
  have hky := InsertionKeyMachine.keyPayload_length t.address H hyb
  rw [hx] at hkx
  rw [hy] at hky
  have hsx := sum_bound xs (fun j => (binaryNat j).length) H hxb
  have hsy := sum_bound t.address (fun j => (binaryNat j).length) H hyb
  rw [hx] at hsx
  rw [hy] at hsy
  let bs := PhysicalRetrievalFactor.mismatchBits xs t.address
  have hbs : bs.length = W := by
    change (PhysicalRetrievalFactor.mismatchBits xs t.address).length = W
    unfold PhysicalRetrievalFactor.mismatchBits
    simp [hx,hy]
  have hpay := PhysicalRetrievalFactor.payload_width (fun _ => false) s t.mask d
    (hs.trans ht.symm) bs
  change (termWords binaryNat ((PhysicalRetrievalFactor.mismatchBits xs t.address).map
    RetrievalCoordinates.degree,GIR.Linear.coefficient s t.mask d)).payload.length ≤ _ at hpay
  rw [PhysicalRetrievalFactor.mismatch_degree,hs,hbs] at hpay
  have hpay' : (RetrievalFactorFold.payload (mismatches xs t.address,
    GIR.Linear.coefficient s t.mask d)).length ≤ 2*(W+1)+4*W+3 := hpay
  have hcost : emissionCost s d xs axis t ≤ emissionBound W H := by
    simp only [emissionCost,AddressMismatch.allowance,emissionBound,hs,hx]
    change (PhysicalRetrievalFactor.mismatchBits xs t.address).length = W at hbs
    rw [hbs]
    omega
  refine ⟨hcost,?_⟩
  unfold uniformScratch preparedWordBound keyBound
  rw [hs,ht]
  omega

def candidatePayloadBound (W H n : Nat) :=
  2*(W+keyBound W H+n)+7

theorem candidate_payload_bound (W H n : Nat) (t : Candidate)
    (hm : t.mask.length = W) (ha : t.address.length = W)
    (hi : t.varId < n) (hb : ∀ j ∈ t.address, (binaryNat j).length ≤ H) :
    t.payload.length ≤ candidatePayloadBound W H n := by
  have hk := InsertionKeyMachine.keyPayload_length t.address H hb
  rw [ha] at hk
  rw [Candidate.payload,encodeRecords_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
    List.length_nil,List.length_replicate,hm]
  unfold candidatePayloadBound keyBound
  omega

/-- Full parser plus callback cost for one visit, including real unary
index scanning and assignment archive restoration. Scratch is independent
of n; the assignment traversal contributes only linearly in n. -/
def uniformVisitCost (W H d n : Nat) :=
  6*candidatePayloadBound W H n+
    (2*(RetrievalCandidateTraversal.workPorts.length*uniformScratch W H d)+125+
     7*(W+d+keyBound W H+W+n)+40+
     3*candidatePayloadBound W H n+
     9*(W+keyBound W H+n)+28+4*n+12+2*n+emissionBound W H)+7

theorem uniform_visit_admission (W H d axis : Nat) (s : Mask) (xs : List Nat)
    (assignment : List Bool) (t : Candidate)
    (hs : s.length = W) (ht : t.mask.length = W)
    (hx : xs.length = W) (hy : t.address.length = W) (ha : axis < W)
    (hi : t.varId < assignment.length)
    (hxb : ∀ j ∈ xs, (binaryNat j).length ≤ H)
    (hyb : ∀ j ∈ t.address, (binaryNat j).length ≤ H) :
    admitted (uniformScratch W H d) s d xs axis assignment t ∧
    6*t.payload.length+
      RetrievalCandidateTraversal.callbackCost (uniformScratch W H d)
        s d xs axis assignment t+7 ≤ uniformVisitCost W H d assignment.length := by
  obtain ⟨hcost,hwork⟩ := visit_uniform_bounds W H d axis s xs t hs ht hx hy ha hxb hyb
  have hbs : (PhysicalRetrievalFactor.mismatchBits xs t.address).length = W := by
    simp [PhysicalRetrievalFactor.mismatchBits,hx,hy]
  refine ⟨⟨hi,hs.trans ht.symm,hx.trans hy.symm,by rw [hbs]; exact ha,hwork⟩,?_⟩
  have hkx := InsertionKeyMachine.keyPayload_length xs H hxb
  have hky := InsertionKeyMachine.keyPayload_length t.address H hyb
  rw [hx] at hkx
  rw [hy] at hky
  have hpay := candidate_payload_bound W H assignment.length t ht hy hi hyb
  have hdrop : (assignment.drop (t.varId+1)).length ≤ assignment.length := by
    simp [List.length_drop]
  unfold RetrievalCandidateTraversal.callbackCost uniformVisitCost
  rw [hs,ht]
  change (InsertionKeyMachine.keyPayload xs).length ≤ keyBound W H at hkx
  change (InsertionKeyMachine.keyPayload t.address).length ≤ keyBound W H at hky
  omega

theorem indexed_budget_uniform (entries : List Candidate) (cost : Candidate → Nat) (V : Nat)
    (h : ∀ t ∈ entries, 6*t.payload.length+cost t+7 ≤ V) :
    IndexedRecordTraversal.budget Candidate.payload cost entries ≤ entries.length*V := by
  induction entries with
  | nil => simp [IndexedRecordTraversal.budget]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [IndexedRecordTraversal.budget,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega


/-- Instantiate the width-based resource envelope on the actual occupied
copy, charging canonical binary addresses and the entire assignment archive.
The number of callbacks is bounded by the existing placement capacity. -/
theorem placed_uniform_budget (g k n d axis H : Nat) (rows : List (List Nat))
    (hg : 0 < g) (hcolor : g ≤ 2^H)
    (hv : validGraph n rows = true) (ha : axis < 2*k)
    (b : List Slot) (hb : b ∈ copies (place g k n rows))
    (s : Slot) (hs : s ∈ b) (assignment : List Bool) (hx : assignment.length = n) :
    let p := place g k n rows
    let xs := p.predicates[s.edge.1]!
    let es := candidates p b
    let S := uniformScratch (2*k) (H+1) d
    (∀ t ∈ es, admitted S s.mask d xs axis assignment t) ∧
    IndexedRecordTraversal.budget Candidate.payload
      (RetrievalCandidateTraversal.callbackCost S s.mask d xs axis assignment) es ≤
        2^(2*k)*uniformVisitCost (2*k) (H+1) d n := by
  let p := place g k n rows
  let xs := p.predicates[s.edge.1]!
  let es := candidates p b
  let S := uniformScratch (2*k) (H+1) d
  obtain ⟨hswidth,_,hxs,haddr,hcount,hadm⟩ :=
    placed_candidate_geometry g k n d axis rows hg hv ha b hb s hs assignment hx
  have hedge (u : Slot) (hu : u ∈ b) : u.edge ∈ edges rows := by
    have hslot : u ∈ p.slots := (copies_cover_slot p u).mpr ⟨b,hb,hu⟩
    rw [← place_edges g k n rows]
    exact List.mem_map.mpr ⟨u,hslot,rfl⟩
  have hxb : ∀ j ∈ xs, (binaryNat j).length ≤ H+1 := by
    intro j hj
    have h := (pair_valid g (2*k) n rows hg hv s.edge (hedge s hs)).2.2 j hj
    exact binaryNat_length_le ((Nat.le_of_lt h).trans hcolor)
  have hall (t : Candidate) (ht : t ∈ es) :
      admitted S s.mask d xs axis assignment t ∧
      6*t.payload.length+
        RetrievalCandidateTraversal.callbackCost S s.mask d xs axis assignment t+7 ≤
          uniformVisitCost (2*k) (H+1) d n := by
    obtain ⟨hi,hm,_,_,_⟩ := hadm t ht
    have hyb : ∀ j ∈ t.address, (binaryNat j).length ≤ H+1 := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      intro j hj
      have h := (pair_valid g (2*k) n rows hg hv u.edge (hedge u hu)).1.2 j hj
      exact binaryNat_length_le ((Nat.le_of_lt h).trans hcolor)
    have h := uniform_visit_admission (2*k) (H+1) d axis s.mask xs assignment t
      hswidth (hm.symm.trans hswidth) hxs (haddr t ht) ha hi hxb hyb
    simpa only [hx] using h
  refine ⟨fun t ht => (hall t ht).1,?_⟩
  exact (indexed_budget_uniform es _ _ (fun t ht => (hall t ht).2)).trans
    (Nat.mul_le_mul_right _ hcount)

#print axioms placed_uniform_budget

#print axioms visit_uniform_bounds
#print axioms candidate_payload_bound
#print axioms uniform_visit_admission
#print axioms indexed_budget_uniform

#print axioms term_origin
#print axioms raw_keys
#print axioms raw_mass
#print axioms advice_table_mass
#print axioms placed_raw_admission
#print axioms scratch_admission
#print axioms placed_candidate_geometry
end GIR.Complexity.RetrievalFactorProducer
