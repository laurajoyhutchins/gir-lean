import GIR.Complexity.Composition.ExecutionDimensionInjection
import GIR.Complexity.Composition.PolyTVisitComposition

/-! Independent transition counts, and the separately needed live-state
workspace proof. An old padded run may be used to certify sizes and the
output, but its time parameter is not used to bound the exact trace. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped

set_option maxHeartbeats 1000000 in
theorem reaches_exactTrace {α β : Type} {M : Stepped α β}
    {S t : Nat} {b : β} {s : M.σ} (h : M.Reaches S b s t) :
    ∃ tr : List M.σ, ExactTrace M s tr b ∧ tr.length ≤ t := by
  induction h with
  | halt ho _ => exact ⟨[],.halt ho,Nat.zero_le _⟩
  | @step s t ho hs _ ih =>
    obtain ⟨tr,ht,hl⟩ := ih
    exact ⟨s::tr,.step ho ht,Nat.succ_le_succ hl⟩

set_option maxHeartbeats 1000000 in
/-- The exact trace fixes the execution length, while the second proof
witness supplies only the reachable-state size invariant and output.
The old time witness is discarded, including any padding at halt. -/
theorem exactTrace_reaches_with_space {α β : Type} {M : Stepped α β}
    {s : M.σ} {xs : List M.σ} {b : β} (ht : ExactTrace M s xs b)
    {S t : Nat} {b' : β} (h : M.Reaches S b' s t) :
    M.Reaches S b' s xs.length := by
  induction ht generalizing t with
  | halt ho =>
    cases h with
    | halt ho' hs => exact .halt ho' hs
    | step hn _ _ => rw [ho] at hn; contradiction
  | step hn _ ih =>
    cases h with
    | halt ho hs => rw [hn] at ho; contradiction
    | step hn' hs hr => exact .step hn' hs (ih hr)

set_option maxHeartbeats 1000000 in
/-- The only bound on the new time parameter comes from the supplied
event injection. The size witness is entirely separate. -/
theorem traceCode_reaches {α β : Type} {M : Stepped α β}
    {a : α} {B S T : Nat} {b : β}
    (hcode : TraceCode M a B) (hspace : M.Runs a T S b) :
    ∃ t : Nat, M.Runs a t S b ∧ t ≤ B := by
  obtain ⟨tr,v,ht,code,hinj⟩ := hcode
  exact ⟨tr.length,exactTrace_reaches_with_space ht hspace,
    steps_le_of_injection _ _ code hinj⟩

set_option maxHeartbeats 1000000 in
/-- Assemble the exact trace of the actual outer loop from local
first-halt traces. This proves the block/offset bound by injection,
rather than appealing to an aggregate loop-running-time theorem.
The local run proofs must already be independently justified. -/
theorem foldWhile_addressCode {α β γ τ : Type} [HasSize τ] [HasSize γ]
    {start : α → Option τ} {nxt : τ → Option τ} {M : Stepped τ β}
    {g : γ → τ → β → γ} {c₀ : α → γ} {a : α} {xs : List τ}
    (ho : Orbit nxt (start a) xs) (v : τ → β) (B S : Nat)
    (hM : ∀ x ∈ xs, M.Runs x B S (v x)) :
    TraceCode (foldWhile start nxt M g c₀) a (xs.length*(B+1)) := by
  classical
  have witness : ∀ x : τ, ∃ tr : List M.σ,
      x ∈ xs → ExactTrace M (M.init x) tr (v x) ∧ tr.length ≤ B := by
    intro x
    by_cases hx : x ∈ xs
    · obtain ⟨tr,ht,hl⟩ := reaches_exactTrace (hM x hx)
      exact ⟨tr,fun _ => ⟨ht,hl⟩⟩
    · exact ⟨[],fun h => False.elim (hx h)⟩
  choose tr htr using witness
  obtain ⟨zs,hz,hlen⟩ := foldWhile_exactTrace
    (start:=start) (nxt:=nxt) (M:=M) (g:=g) (c₀:=c₀)
    ho tr v (c₀ a) (fun x hx => (htr x hx).1)
  let bs := xs.map (fun x => (tr x).length+1)
  have hb : ∀ b ∈ bs, b ≤ B+1 := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact Nat.add_le_add_right (htr x hx).2 1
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
      have hlen' : bs.length = xs.length := List.length_map _
      rw [hlen']
    refine ⟨fun i => Fin.cast hcard (e (address i)),?_⟩
    intro i j hij
    apply ha
    apply e.injective
    exact Fin.ext (congrArg (fun k : Fin (xs.length*(B+1)) => k.val) hij)
  exact ⟨zs,_,hz,hc⟩

set_option maxHeartbeats 1000000 in
/-- Uniform envelope of the outer loop using the cardinality of the
visit domain and the block/offset injection for actual transitions.
The generic existing fold run is used solely for space and output. -/
theorem envelope_foldWhile_address_runs {α β γ τ : Type} [HasSize τ] [HasSize γ]
    {start : α → Option τ} {nxt : τ → Option τ} {M : Stepped τ β}
    {g : γ → τ → β → γ} {c₀ : α → γ} {a : α} {xs : List τ}
    (ho : Orbit nxt (start a) xs) (v : τ → β) (V B Sx Sc : Nat)
    (hV : xs.length ≤ V)
    (hM : ∀ x ∈ xs, M.Runs x B B (v x))
    (hx : ∀ x ∈ xs, size x ≤ Sx)
    (hc : ∀ l, l <+: xs → size (l.foldl (fun c x => g c x (v x)) (c₀ a)) ≤ Sc)
    (K J d e m h z : Nat)
    (hv : V ≤ K*(m+2)^d*2^h)
    (hb : B ≤ J*(m+2)^e*2^z)
    (hs : Sx+Sc ≤ K*(m+2)^d*2^h) :
    let E := (K+1)*(J+1)*(m+2)^(d+e)*2^(h+z)
    (foldWhile start nxt M g c₀).Runs a E E
      (xs.foldl (fun c x => g c x (v x)) (c₀ a)) := by
  have hcode := foldWhile_addressCode (start:=start) (g:=g) (c₀:=c₀) ho v B B hM
  have hspace := bounded_foldWhile_runs (start:=start) (g:=g) (c₀:=c₀) ho v V B Sx Sc B hV hM hx hc
  obtain ⟨t,hr,ht⟩ := traceCode_reaches hcode hspace
  obtain ⟨hcount,hsize⟩ := visit_envelope K J d e m h z V B (Sx+Sc) hv hb hs
  exact hr.mono (ht.trans ((Nat.mul_le_mul_right _ hV).trans hcount)) (by omega)

#print axioms reaches_exactTrace
#print axioms exactTrace_reaches_with_space
#print axioms traceCode_reaches
#print axioms foldWhile_addressCode
#print axioms envelope_foldWhile_address_runs
end GIR.Complexity.ExecutionInjection
