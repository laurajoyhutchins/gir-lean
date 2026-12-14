import GIR.Complexity.Composition.PolyTVisitComposition
import GIR.Complexity.Enumeration.PolyTCursorControl
import GIRSignedFold
import GIR.Foundations.ResourceFold
import GIR.Complexity.Representation.EncodedSize

/-! Contextual signed fold of actual stepped subcomputations. The proof-side
orbit is never part of the live state. Nonleaf cursor visits do not invoke
the body, and every selected visit runs it to completion. -/
namespace GIR.Complexity.PolyTContextLoop
open Groundwork Groundwork.Stepped
set_option maxHeartbeats 400000

variable {α β τ : Type}

def guard (select : α → Option β) (D : Stepped β Int) : Stepped α Int where
  σ := Option D.σ
  init a := (select a).map D.init
  step s := s.map D.step
  out s := s.elim (some 0) D.out

theorem guard_reaches (select : α → Option β) (D : Stepped β Int)
    {s : D.σ} {z : Int} {T S : Nat} (h : D.Reaches S z s T) :
    (guard select D).Reaches (S+1) z (some s) T := by
  induction h with
  | halt ho hs => exact .halt ho (by change size _ + 1 ≤ _; omega)
  | step ho hs _ ih => exact .step ho (by change size _ + 1 ≤ _; omega) ih

theorem guard_runs (select : α → Option β) (D : Stepped β Int)
    (a : α) (v : β → Int) (T S : Nat)
    (h : ∀ b, select a = some b → D.Runs b T S (v b)) :
    (guard select D).Runs a T (S+1) ((select a).elim 0 v) := by
  cases he : select a with
  | none =>
    change (guard select D).Reaches _ _ ((select a).map D.init) _
    rw [he]
    exact .halt rfl (by change 1 ≤ S+1; omega)
  | some b =>
    change (guard select D).Reaches _ _ ((select a).map D.init) _
    rw [he]
    exact guard_reaches select D (h b he)

@[instance_reducible] noncomputable def guardPoly [Enc α] [Enc β] (select : α → Option β)
    (D : Stepped β Int) [IsPolyT D] (hs : PolyT select) : IsPolyT (guard select D) where
  enc := inferInstanceAs (Enc (Option D.σ))
  carried := inferInstanceAs (Carried (Option D.σ))
  init := by
    change PolyT (fun a => (select a).map D.init)
    exact PolyT.optionMap (f := fun (_ : α) b => D.init b)
      (PolyT.comp (IsPolyT.init (M:=D)) PolyT.id'.snd) hs
  step := by
    change PolyT (fun s : Option D.σ => s.map D.step)
    exact PolyT.optionMap (f := fun (_ : Option D.σ) s => D.step s)
      (PolyT.comp (IsPolyT.step (M:=D)) PolyT.id'.snd) PolyT.id'
  out := by
    change PolyT (fun s : Option D.σ => s.elim (some (0 : Int)) D.out)
    exact PolyT.optionElim (f := fun (_ : Option D.σ) s => D.out s) PolyT.id'
      (PolyT.const (some (0 : Int))) (PolyT.comp (IsPolyT.out (M:=D)) PolyT.id'.snd)

def startWith (start : α → Option τ) (a : α) : Option (α × τ) :=
  (start a).map (fun c => (a,c))
def nextWith (next : α → τ → Option τ) (p : α × τ) : Option (α × τ) :=
  (next p.1 p.2).map (fun c => (p.1,c))

def machine [HasSize α] [HasSize τ] (start : α → Option τ)
    (next : α → τ → Option τ) (select : α → τ → Option β)
    (D : Stepped β Int) : Stepped α Int :=
  foldWhile (startWith start) (nextWith next)
    (guard (fun p : α × τ => select p.1 p.2) D)
    (fun z _ v => z+v) (fun _ => 0)

theorem orbit_context (a : α) (next : α → τ → Option τ) {o : Option τ} {xs : List τ}
    (h : Orbit (next a) o xs) :
    Orbit (nextWith next) (o.map (fun c => (a,c))) (xs.map (fun c => (a,c))) := by
  induction h with
  | nil => exact .nil
  | cons h ih => exact .cons ih

theorem fold_add_len {δ : Type} (v : δ → Int) (xs : List δ) (z : Int) (B : Nat)
    (h : ∀ x ∈ xs, len (v x) ≤ B) :
    len (xs.foldl (fun a x => a+v x) z) ≤ len z + xs.length*B :=
  GIR.ResourceAlgebra.uniform_growth xs (fun a x => a+v x) len z B
    (fun x hx a => (GIR.AnthropicProbe.signedAdd_len a (v x)).trans
      (Nat.add_le_add_left (h x hx) (len a)))

theorem size_int_le_len (z : Int) : size z ≤ len z := EncodedSize.size_le_len z

/-- Absolute mass grows additively, even when signed summands cancel. -/
private theorem fold_abs_le {δ : Type} (v : δ → Int) (xs : List δ)
    (z : Int) (Q : Nat) (h : ∀ x ∈ xs, (v x).natAbs ≤ Q) :
    (xs.foldl (fun a x => a+v x) z).natAbs ≤ z.natAbs+xs.length*Q := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    have ha := Int.natAbs_add_le z (v x)
    have hx := h x (by simp)
    have ht := ih (z+v x) (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Signed accumulation needs logarithmic additional magnitude bits,
not one copy of the summand encoding per visit. This bounds every prefix
by applying it to that prefix, without assuming nonnegative terms. -/
theorem fold_add_len_log {δ : Type} (v : δ → Int) (xs : List δ)
    (J B : Nat) (hJ : xs.length ≤ J) (hB : ∀ x ∈ xs, len (v x) ≤ B) :
    len (xs.foldl (fun a x => a+v x) 0) ≤ 3*(B+Nat.size J+1)+5 := by
  have hb : ∀ x ∈ xs, (v x).natAbs ≤ 2^B := by
    intro x hx
    have h := hB x hx
    rw [len_int] at h
    have hs : Nat.size (v x).natAbs ≤ B := by omega
    exact (Nat.le_of_lt (Nat.size_le.mp hs))
  have hm := fold_abs_le v xs 0 (2^B) hb
  have hJpow : J < 2^(Nat.size J) := Nat.size_le.mp le_rfl
  have hmass : (xs.foldl (fun a x => a+v x) 0).natAbs ≤ 2^(B+Nat.size J) := by
    rw [Nat.pow_add]
    have ht := Nat.mul_le_mul_right (2^B) (hJ.trans (Nat.le_of_lt hJpow))
    rw [Nat.mul_comm (2^(Nat.size J)) (2^B)] at ht
    have hm' : (xs.foldl (fun a x => a+v x) 0).natAbs ≤ xs.length*2^B := by simpa using hm
    exact hm'.trans ht
  have hs : Nat.size (xs.foldl (fun a x => a+v x) 0).natAbs ≤ B+Nat.size J+1 := by
    apply Nat.size_le.mpr
    rw [Nat.pow_succ]
    have hp := Nat.two_pow_pos (B+Nat.size J)
    omega
  rw [len_int]
  omega

theorem runs [HasSize α] [HasSize τ] (start : α → Option τ)
    (next : α → τ → Option τ) (select : α → τ → Option β) (D : Stepped β Int)
    (a : α) (xs : List τ) (v : β → Int) (T S X B : Nat)
    (ho : Orbit (next a) (start a) xs)
    (hx : ∀ c ∈ xs, size c ≤ X)
    (hD : ∀ c ∈ xs, ∀ b, select a c = some b → D.Runs b T S (v b))
    (hv : ∀ c ∈ xs, ∀ b, select a c = some b → len (v b) ≤ B) :
    (machine start next select D).Runs a (xs.length*(T+1))
      (size a+X+(len (0 : Int)+xs.length*(B+len (0 : Int)))+S+2)
      (xs.foldl (fun z c => z+(select a c).elim 0 v) 0) := by
  let ys := xs.map (fun c => (a,c))
  let w := fun p : α × τ => (select p.1 p.2).elim 0 v
  have ho' : Orbit (nextWith next) (startWith start a) ys := orbit_context a next ho
  have hR : ∀ p ∈ ys, (guard (fun p : α × τ => select p.1 p.2) D).Runs p T (S+1) (w p) := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact guard_runs _ D _ v T S (hD c hc)
  have hX : ∀ p ∈ ys, size p ≤ size a+X := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact Nat.add_le_add_left (hx c hc) _
  have hV : ∀ p ∈ ys, len (w p) ≤ B+len (0 : Int) := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    dsimp [w]
    cases he : select a c with
    | none => simp
    | some b => exact (hv c hc b he).trans (Nat.le_add_right _ _)
  have hC : ∀ l, l <+: ys → size (l.foldl (fun z p => z+w p) 0) ≤
      len (0 : Int)+xs.length*(B+len (0 : Int)) := by
    intro l hl
    have h := fold_add_len w l 0 _ (fun p hp => hV p (hl.sublist.subset hp))
    have hlen : l.length ≤ xs.length := by simpa [ys] using hl.sublist.length_le
    exact (size_int_le_len _).trans (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _))
  have hr := bounded_foldWhile_runs (M:=guard (fun p : α × τ => select p.1 p.2) D)
    (g:=fun z (_ : α × τ) v => z+v) (c₀:=fun _ => 0) ho' w xs.length T
    (size a+X) (len (0 : Int)+xs.length*(B+len (0 : Int))) (S+1)
    (by simp [ys]) hR hX hC
  simp only [ys,List.foldl_map,w] at hr
  exact hr.mono le_rfl (by omega)

theorem runs_with_log_sum [HasSize α] [HasSize τ] (start : α → Option τ)
    (next : α → τ → Option τ) (select : α → τ → Option β) (D : Stepped β Int)
    (a : α) (xs : List τ) (v : β → Int) (T S X B : Nat)
    (ho : Orbit (next a) (start a) xs)
    (hx : ∀ c ∈ xs, size c ≤ X)
    (hD : ∀ c ∈ xs, ∀ b, select a c = some b → D.Runs b T S (v b))
    (hv : ∀ c ∈ xs, ∀ b, select a c = some b → len (v b) ≤ B) :
    (machine start next select D).Runs a (xs.length*(T+1))
      (size a+X+(min (len (0 : Int)+xs.length*(B+len (0 : Int))) (3*(B+len (0 : Int)+Nat.size xs.length+1)+5))+S+2)
      (xs.foldl (fun z c => z+(select a c).elim 0 v) 0) := by
  let ys := xs.map (fun c => (a,c))
  let w := fun p : α × τ => (select p.1 p.2).elim 0 v
  have ho' : Orbit (nextWith next) (startWith start a) ys := orbit_context a next ho
  have hR : ∀ p ∈ ys, (guard (fun p : α × τ => select p.1 p.2) D).Runs p T (S+1) (w p) := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact guard_runs _ D _ v T S (hD c hc)
  have hX : ∀ p ∈ ys, size p ≤ size a+X := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    exact Nat.add_le_add_left (hx c hc) _
  have hV : ∀ p ∈ ys, len (w p) ≤ B+len (0 : Int) := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    dsimp [w]
    cases he : select a c with
    | none => simp
    | some b => exact (hv c hc b he).trans (Nat.le_add_right _ _)
  have hC : ∀ l, l <+: ys → size (l.foldl (fun z p => z+w p) 0) ≤
      min (len (0 : Int)+xs.length*(B+len (0 : Int)))
        (3*(B+len (0 : Int)+Nat.size xs.length+1)+5) := by
    intro l hl
    have hlen : l.length ≤ xs.length := by simpa [ys] using hl.sublist.length_le
    have h := fold_add_len w l 0 _ (fun p hp => hV p (hl.sublist.subset hp))
    have hg := fold_add_len_log w l xs.length (B+len (0 : Int)) hlen
      (fun p hp => hV p (hl.sublist.subset hp))
    exact (size_int_le_len _).trans (le_min
      (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)) hg)
  have hr := bounded_foldWhile_runs (M:=guard (fun p : α × τ => select p.1 p.2) D)
    (g:=fun z (_ : α × τ) v => z+v) (c₀:=fun _ => 0) ho' w xs.length T
    (size a+X) (min (len (0 : Int)+xs.length*(B+len (0 : Int))) (3*(B+len (0 : Int)+Nat.size xs.length+1)+5)) (S+1)
    (by simp [ys]) hR hX hC
  simp only [ys,List.foldl_map,w] at hr
  exact hr.mono le_rfl (by omega)

@[instance_reducible] noncomputable def machinePoly [Enc α] [Enc β] [Enc τ] [HasSize α] [HasSize τ] [Carried α] [Carried τ]
    (start : α → Option τ) (next : α → τ → Option τ) (select : α → τ → Option β)
    (D : Stepped β Int) [IsPolyT D]
    (hs : PolyT start) (hn : PolyT (fun p : α × τ => next p.1 p.2))
    (hp : PolyT (fun p : α × τ => select p.1 p.2)) : IsPolyT (machine start next select D) := by
  letI := guardPoly (fun p : α × τ => select p.1 p.2) D hp
  apply IsPolyT.foldWhile
  · exact PolyT.optionMap (f:=fun a c => (a,c)) (by fun_prop) hs
  · exact PolyT.optionMap (f:=fun (p : α × τ) c => (p.1,c)) (by fun_prop) hn
  · fun_prop
  · exact PolyT.const 0

#print axioms guard_runs
#print axioms runs
#print axioms runs_with_log_sum
#print axioms machinePoly
end GIR.Complexity.PolyTContextLoop
