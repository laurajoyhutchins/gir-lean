import GIR.Complexity.Composition.ExecutionLoopInjection
import GIR.Complexity.Composition.PolyTDenseTraversal

/-! Independent occurrence-address composition for the real prepared
counter. All four controller layers are instantiated; only the
individual contraction's address construction remains a premise.
No use of ContractRuns, totalBudget, body_runs or the acceptance theorem. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped
open PolyTTraversal PolyTDenseTraversal ProducerControl
open GIR.Counting GIR.RobustRetrieval

set_option maxHeartbeats 1000000 in
/-- First-halt trace with a genuine injection into an independently
specified finite domain. The output is not used to count events. -/
def TraceCode {α β : Type} (M : Stepped α β) (a : α) (B : Nat) : Prop :=
  ∃ xs : List M.σ, ∃ b : β, ExactTrace M (M.init a) xs b ∧
    ∃ code : Fin xs.length → Fin B, Function.Injective code

set_option maxHeartbeats 1000000 in
theorem traceCode_mono {α β : Type} {M : Stepped α β} {a : α} {B C : Nat}
    (h : TraceCode M a B) (hBC : B ≤ C) : TraceCode M a C := by
  obtain ⟨xs,b,ht,code,hi⟩ := h
  refine ⟨xs,b,ht,fun i => ⟨(code i).val, (code i).isLt.trans_le hBC⟩,?_⟩
  intro i j he
  apply hi
  exact Fin.ext (congrArg (fun k : Fin C => k.val) he)

set_option maxHeartbeats 1000000 in
theorem exactTrace_guard {α β : Type} (select : α → Option β) (D : Stepped β Int)
    {s : D.σ} {xs : List D.σ} {b : Int} (h : ExactTrace D s xs b) :
    ExactTrace (PolyTContextLoop.guard select D) (some s) (xs.map some) b := by
  induction h with
  | halt ho => exact .halt ho
  | step hn _ ih => exact .step hn ih

set_option maxHeartbeats 1000000 in
theorem guard_traceCode {α β : Type} (select : α → Option β)
    (D : Stepped β Int) (a : α) (B : Nat)
    (h : ∀ b, select a = some b → TraceCode D b B) :
    TraceCode (PolyTContextLoop.guard select D) a B := by
  cases he : select a with
  | none =>
    refine ⟨[],0,?_,fun i => Fin.elim0 i,?_⟩
    · change ExactTrace (PolyTContextLoop.guard select D)
        ((select a).map D.init) [] 0
      rw [he]
      exact .halt rfl
    · intro i
      exact Fin.elim0 i
  | some b =>
    obtain ⟨xs,v,ht,code,hi⟩ := h b he
    refine ⟨xs.map some,v,?_,?_,?_⟩
    · change ExactTrace (PolyTContextLoop.guard select D)
        ((select a).map D.init) (xs.map some) v
      rw [he]
      exact exactTrace_guard select D ht
    · exact fun i => code (Fin.cast (List.length_map some) i)
    · intro i j hij
      have hcast := hi hij
      exact Fin.ext (congrArg (fun k : Fin xs.length => k.val) hcast)

set_option maxHeartbeats 1000000 in
/-- Exact guard and controller handoff accounting. The product address
is (cursor occurrence, local transition offset including the handoff).
The cardinality premise concerns each local body, never the aggregate
context machine. Unselected visits have an empty body but one handoff. -/
theorem contextLoop_traceCode {α β τ : Type} [HasSize α] [HasSize τ]
    (start : α → Option τ) (next : α → τ → Option τ)
    (select : α → τ → Option β) (D : Stepped β Int)
    (a : α) (xs : List τ) (B : Nat)
    (ho : Orbit (next a) (start a) xs)
    (hD : ∀ c ∈ xs, ∀ b, select a c = some b → TraceCode D b B) :
    TraceCode (PolyTContextLoop.machine start next select D) a
      (xs.length*(B+1)) := by
  classical
  let ys := xs.map (fun c => (a,c))
  let G := PolyTContextLoop.guard (fun p : α × τ => select p.1 p.2) D
  have hguard : ∀ p ∈ ys, TraceCode G p B := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact guard_traceCode _ D _ B (hD c hc)
  have witness : ∀ p : α × τ, ∃ tr : List G.σ, ∃ v : Int,
      p ∈ ys → ExactTrace G (G.init p) tr v ∧
        ∃ code : Fin tr.length → Fin B, Function.Injective code := by
    intro p
    by_cases hp : p ∈ ys
    · obtain ⟨tr,v,ht,hc⟩ := hguard p hp
      exact ⟨tr,v,fun _ => ⟨ht,hc⟩⟩
    · exact ⟨[],0,fun h => False.elim (hp h)⟩
  choose tr v hv using witness
  have ho' : Orbit (PolyTContextLoop.nextWith next)
      (PolyTContextLoop.startWith start a) ys :=
    PolyTContextLoop.orbit_context a next ho
  obtain ⟨zs,hz,hlen⟩ := foldWhile_exactTrace
    (start := PolyTContextLoop.startWith start)
    (nxt := PolyTContextLoop.nextWith next)
    (M := G) (g := fun z _ b => z+b) (c₀ := fun _ => 0)
    ho' tr v 0 (fun p hp => (hv p hp).1)
  let bs := ys.map (fun p => (tr p).length+1)
  have hb : ∀ b ∈ bs, b ≤ B+1 := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨code,hi⟩ := (hv p hp).2
    exact Nat.add_le_add_right (steps_le_of_injection _ _ code hi) 1
  have hl : zs.length = bs.sum := hlen
  let address : Fin zs.length → Fin bs.length × Fin (B+1) :=
    fun i => blockCode bs (B+1) hb (Fin.cast hl i)
  have ha : Function.Injective address := by
    intro i j he
    have hh := blockCode_injective bs (B+1) hb he
    exact Fin.ext (congrArg (fun k : Fin bs.sum => k.val) hh)
  let e := Fintype.equivFin (Fin bs.length × Fin (B+1))
  have hc : ∃ code : Fin zs.length → Fin (xs.length*(B+1)),
      Function.Injective code := by
    have hcard : Fintype.card (Fin bs.length × Fin (B+1)) =
        xs.length * (B+1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hlen' : bs.length = xs.length := by
        dsimp [bs,ys]
        simp only [List.length_map]
      rw [hlen']
    refine ⟨fun i => Fin.cast hcard (e (address i)),?_⟩
    intro i j hij
    apply ha
    apply e.injective
    exact Fin.ext (congrArg (fun k : Fin (xs.length*(B+1)) => k.val) hij)
  exact ⟨zs,ys.foldl (fun z p => z+v p) 0,hz,hc⟩

set_option maxHeartbeats 1000000 in
/-- Instantiate every mask cursor visit, including the internal nodes and
return phases. The leaf list is used only to discharge payload admission. -/
theorem masks_traceCode {α β : Type} [HasSize α]
    (n cap : α → Nat) (build : α → Mask → β) (D : Stepped β Int)
    (a : α) (B : Nat)
    (h : ∀ m ∈ boundedWeightMasks (n a) (cap a), TraceCode D (build a m) B) :
    TraceCode (masks n cap build D) a (2*maskNodeCount (n a) (cap a)*(B+1)) := by
  obtain ⟨xs,hl,ho,hp,_⟩ := mask_orbit (n a) (cap a)
  have hc := contextLoop_traceCode
    (fun a => maskStart (n a) (cap a)) (fun _ => maskNextOption)
    (fun a c => (maskPayload c).map (build a)) D a xs B ho (by
      intro c hc b hb
      cases he : maskPayload c with
      | none => simp [he] at hb
      | some m =>
        have hm := List.mem_filterMap.mpr ⟨c,hc,he⟩
        rw [hp] at hm
        have e : b = build a m := by simpa [he] using hb.symm
        rw [e]
        exact h m hm)
  simpa only [masks,hl] using hc

set_option maxHeartbeats 1000000 in
/-- Both advice cursors include all internal visits, not just complete
advice vectors. Repeated occurrences are never deduplicated. -/
theorem advice_traceCode {α β : Type} [HasSize α]
    (rad : α → List Nat) (build : α → List Nat → β) (D : Stepped β Int)
    (a : α) (B : Nat)
    (h : ∀ d ∈ choices ((rad a).map List.range), TraceCode D (build a d) B) :
    TraceCode (advice rad build D) a (2*choiceNodes (rad a)*(B+1)) := by
  obtain ⟨xs,hl,ho,hp,_⟩ := choice_orbit (rad a)
  have hc := contextLoop_traceCode (fun a => choiceStart (rad a))
    (fun _ => choiceNextOption) (fun a c => (choicePayload c).map (build a))
    D a xs B ho (by
      intro c hc b hb
      cases he : choicePayload c with
      | none => simp [he] at hb
      | some d =>
        have hd := List.mem_filterMap.mpr ⟨c,hc,he⟩
        rw [hp] at hd
        have e : b = build a d := by simpa [he] using hb.symm
        rw [e]
        exact h d hd)
  simpa only [advice,hl] using hc

set_option maxHeartbeats 1000000 in
theorem axes_traceCode {α β : Type} [HasSize α]
    (w : α → Nat) (build : α → Nat → β) (D : Stepped β Int)
    (a : α) (B : Nat)
    (h : ∀ i ∈ List.range (w a), TraceCode D (build a i) B) :
    TraceCode (axes w build D) a (w a*(B+1)) := by
  have hc := contextLoop_traceCode (fun a => axisStart (w a))
    (fun a i => axisNext (w a) i) (fun a i => some (build a i))
    D a (List.range (w a)) B (axis_orbit _) (by
      intro i hi b hb
      cases hb
      exact h i hi)
  simpa only [axes,List.length_range] using hc

set_option maxHeartbeats 1000000 in
/-- Explicit cardinality of the four-level product with one extra
handoff slot at each level. It is not taken from the runtime envelope. -/
def traversalAddressCount (p : PreparedOutput) (B : Nat) : Nat :=
  let A := 2*choiceNodes (radices p)
  let M := 2*maskNodeCount (incidences p) p.2
  A*(width p*(A*(M*(B+1)+1)+1)+1)

set_option maxHeartbeats 1000000 in
/-- The actual signed traversal has a composed occurrence injection,
conditional solely on independent local contraction addresses. -/
theorem signedBody_traceCode (D : Contraction) (p : PreparedOutput) (B : Nat)
    (h : ∀ e ∈ choices ((radices p).map List.range),
      ∀ i ∈ List.range (width p),
      ∀ g ∈ choices ((radices p).map List.range),
      ∀ m ∈ boundedWeightMasks (incidences p) p.2,
        TraceCode D ((((p,e),i),g),m) B) :
    TraceCode (signedBody D) p (traversalAddressCount p B) := by
  unfold signedBody traversalAddressCount
  apply advice_traceCode
  intro e he
  change TraceCode (axisBody D) (p,e) _
  unfold axisBody
  apply axes_traceCode
  intro i hi
  change TraceCode (gammaBody D) ((p,e),i) _
  unfold gammaBody
  apply advice_traceCode
  intro g hg
  change TraceCode (maskBody D) (((p,e),i),g) _
  unfold maskBody
  apply masks_traceCode
  intro m hm
  exact h e he i hi g hg m hm

set_option maxHeartbeats 1000000 in
theorem exactTrace_mapOut {α β γ : Type} {M : Stepped α β} (f : β → γ)
    {s : M.σ} {xs : List M.σ} {b : β} (h : ExactTrace M s xs b) :
    ExactTrace (M.mapOut f) s xs (f b) := by
  induction h with
  | halt ho =>
    apply ExactTrace.halt
    change (M.out _).map f = _
    rw [ho]
    rfl
  | step hn _ ih =>
    apply ExactTrace.step
    · change (M.out _).map f = none
      rw [hn]
      rfl
    · exact ih

set_option maxHeartbeats 1000000 in
/-- Includes the actual Nat output projection, with no additional
Stepped transitions. The physical cost of that projection is still
part of the compiler audit, not silently treated as constant. -/
theorem denseBody_traceCode (D : Contraction) (p : PreparedOutput) (B : Nat)
    (h : ∀ e ∈ choices ((radices p).map List.range),
      ∀ i ∈ List.range (width p),
      ∀ g ∈ choices ((radices p).map List.range),
      ∀ m ∈ boundedWeightMasks (incidences p) p.2,
        TraceCode D ((((p,e),i),g),m) B) :
    TraceCode (body D) p (traversalAddressCount p B) := by
  obtain ⟨xs,b,ht,hc⟩ := signedBody_traceCode D p B h
  exact ⟨xs,b.toNat,exactTrace_mapOut Int.toNat ht,hc⟩

#print axioms contextLoop_traceCode
#print axioms masks_traceCode
#print axioms advice_traceCode
#print axioms axes_traceCode
#print axioms signedBody_traceCode
#print axioms denseBody_traceCode
end GIR.Complexity.ExecutionInjection
