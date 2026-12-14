import GIR.Complexity.Composition.ExecutionInjection

/-! Trace-level composition of event addresses for the actual generic loop.
Every body transition is followed by exactly one controller handoff.
The size and number of local traces are separate obligations. -/
namespace GIR.Complexity.ExecutionInjection
open Groundwork Stepped

section Loop

variable {α β γ τ : Type} [HasSize τ] [HasSize γ]
variable {start : α → Option τ} {nxt : τ → Option τ}
variable {M : Stepped τ β} {g : γ → τ → β → γ} {c₀ : α → γ}

set_option maxHeartbeats 1000000 in
/-- Independently replay a single exact body trace inside the actual
foldWhile state machine. The additional event is the accumulator update
and transfer to the next iteration, even if the body halts immediately. -/
theorem foldWhile_trace_body {x : τ} {c r : γ} {b : β}
    {s : M.σ} {xs : List M.σ}
    {ys : List (foldWhile start nxt M g c₀).σ}
    (h : ExactTrace M s xs b)
    (hr : ExactTrace (foldWhile start nxt M g c₀)
      (foldGo M (g c x b) (nxt x)) ys r) :
    ∃ zs : List (foldWhile start nxt M g c₀).σ,
      zs.length = xs.length+1 ∧
      ExactTrace (foldWhile start nxt M g c₀) (.inl (x,c,s)) (zs++ys) r := by
  induction h with
  | @halt s b ho =>
    refine ⟨[.inl (x,c,s)],rfl,?_⟩
    apply ExactTrace.step rfl
    change ExactTrace (foldWhile start nxt M g c₀)
      (match M.out s with
       | some v => foldGo M (g c x v) (nxt x)
       | none => .inl (x,c,M.step s)) ys r
    rw [ho]
    exact hr
  | @step s xs b hn ht ih =>
    obtain ⟨zs,hlen,hz⟩ := ih hr
    have hlen' : zs.length + 1 = xs.length + 1 + 1 :=
      congrArg (fun n : Nat => n + 1) hlen
    refine ⟨.inl (x,c,s)::zs,hlen',?_⟩
    apply ExactTrace.step rfl
    change ExactTrace (foldWhile start nxt M g c₀)
      (match M.out s with
       | some v => foldGo M (g c x v) (nxt x)
       | none => .inl (x,c,M.step s)) (zs++ys) r
    rw [hn]
    exact hz

set_option maxHeartbeats 1000000 in
/-- Trace occurrence decomposition for the existing controller orbit,
without a preexisting bound on the loop's running time or workspace. -/
theorem foldWhile_exactTrace {o : Option τ} {xs : List τ}
    (ho : Orbit nxt o xs) (trace : τ → List M.σ) (v : τ → β)
    (c : γ) (hM : ∀ x ∈ xs, ExactTrace M (M.init x) (trace x) (v x)) :
    ∃ zs : List (foldWhile start nxt M g c₀).σ,
      ExactTrace (foldWhile start nxt M g c₀) (foldGo M c o) zs
        (xs.foldl (fun acc x => g acc x (v x)) c) ∧
      zs.length = (xs.map fun x => (trace x).length+1).sum := by
  induction ho generalizing c with
  | nil => exact ⟨[],.halt rfl,rfl⟩
  | @cons x xs ho ih =>
    obtain ⟨ys,hy,hylen⟩ := ih (g c x (v x))
      (fun y hy => hM y (List.mem_cons_of_mem _ hy))
    obtain ⟨zs,hzlen,hz⟩ := foldWhile_trace_body
      (start := start) (nxt := nxt) (g := g) (c₀ := c₀)
      (hM x List.mem_cons_self) hy
    refine ⟨zs++ys,hz,?_⟩
    simp only [List.length_append,hzlen,hylen,List.map_cons,List.sum_cons]

set_option maxHeartbeats 1000000 in
/-- Eliminate existential local traces one actual orbit occurrence at a
time. No function selecting witnesses on the entire cursor type is needed.
The resulting block lengths retain the per-occurrence specification. -/
theorem foldWhile_exactTrace_blocks {o : Option τ} {xs : List τ}
    (ho : Orbit nxt o xs) (c : γ) (R : τ → Nat → Prop)
    (hM : ∀ x ∈ xs, ∃ tr : List M.σ, ∃ b : β,
      ExactTrace M (M.init x) tr b ∧ R x (tr.length+1)) :
    ∃ zs : List (foldWhile start nxt M g c₀).σ, ∃ r : γ, ∃ bs : List Nat,
      ExactTrace (foldWhile start nxt M g c₀) (foldGo M c o) zs r ∧
      zs.length = bs.sum ∧ List.Forall₂ R xs bs := by
  induction ho generalizing c with
  | nil => exact ⟨[],c,[],.halt rfl,rfl,.nil⟩
  | @cons x xs ho ih =>
    obtain ⟨tr,b,ht,hR⟩ := hM x List.mem_cons_self
    obtain ⟨ys,r,bs,hy,hylen,hbs⟩ := ih (g c x b)
      (fun y hy => hM y (List.mem_cons_of_mem _ hy))
    obtain ⟨zs,hzlen,hz⟩ := foldWhile_trace_body
      (start := start) (nxt := nxt) (g := g) (c₀ := c₀) ht hy
    refine ⟨zs++ys,r,(tr.length+1)::bs,hz,?_,.cons hR hbs⟩
    simp only [List.length_append,hzlen,hylen,List.sum_cons]

end Loop

/-- The block list has exactly one entry per cursor occurrence. -/
theorem occurrenceBlocks_length {τ : Type} {R : τ → Nat → Prop}
    {xs : List τ} {bs : List Nat} (h : List.Forall₂ R xs bs) :
    bs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

/-- A uniform local capacity bounds every entry of the block list. -/
theorem occurrenceBlocks_bound {τ : Type} {B : Nat}
    {xs : List τ} {bs : List Nat}
    (h : List.Forall₂ (fun (_ : τ) n => n ≤ B) xs bs) :
    ∀ b ∈ bs, b ≤ B := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx
    · exact ih b hb

/-- When exact local lengths are known, recover the exact block list. -/
theorem occurrenceBlocks_eq_map {τ : Type} {cap : τ → Nat}
    {xs : List τ} {bs : List Nat}
    (h : List.Forall₂ (fun x n => n = cap x) xs bs) :
    bs = xs.map cap := by
  induction h with
  | nil => rfl
  | cons hx _ ih => simp only [List.map_cons,hx,ih]

set_option maxHeartbeats 1000000 in
/-- Decode a transition's exact occurrence index into (block, offset).
Empty blocks are skipped; neither the state nor its value is the key. -/
def blockAddress : List Nat → Nat → Nat × Nat
  | [], _ => (0,0)
  | b::bs, j =>
    if j < b then (0,j)
    else let p := blockAddress bs (j-b); (p.1+1,p.2)

set_option maxHeartbeats 1000000 in
theorem blockAddress_bounds (bs : List Nat) (B j : Nat)
    (hb : ∀ b ∈ bs, b ≤ B) (hj : j < bs.sum) :
    (blockAddress bs j).1 < bs.length ∧ (blockAddress bs j).2 < B := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    simp only [List.sum_cons] at hj
    by_cases h : j < b
    · have hB := hb b List.mem_cons_self
      simp only [blockAddress,ite_eq_left h,List.length_cons]
      exact ⟨by omega,by omega⟩
    · have h' : j-b < bs.sum := by omega
      obtain ⟨h1,h2⟩ := ih (j-b)
        (fun k hk => hb k (List.mem_cons_of_mem _ hk)) h'
      simp only [blockAddress,ite_eq_right h,List.length_cons]
      exact ⟨by omega,h2⟩

set_option maxHeartbeats 1000000 in
theorem blockAddress_injective (bs : List Nat) (i j : Nat)
    (hi : i < bs.sum) (hj : j < bs.sum)
    (he : blockAddress bs i = blockAddress bs j) : i = j := by
  induction bs generalizing i j with
  | nil => simp at hi
  | cons b bs ih =>
    simp only [List.sum_cons] at hi hj
    by_cases hI : i < b
    · by_cases hJ : j < b
      · simpa only [blockAddress,ite_eq_left hI,ite_eq_left hJ,Prod.mk.injEq,true_and] using he
      · have hh := congrArg Prod.fst he
        simp only [blockAddress,ite_eq_left hI,ite_eq_right hJ] at hh
        omega
    · by_cases hJ : j < b
      · have hh := congrArg Prod.fst he
        simp only [blockAddress,ite_eq_right hI,ite_eq_left hJ] at hh
        omega
      · have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [blockAddress,ite_eq_right hI,ite_eq_right hJ] at h1 h2
        have h : blockAddress bs (i-b) = blockAddress bs (j-b) :=
          Prod.ext (by omega) h2
        have hs := ih (i-b) (j-b) (by omega) (by omega) h
        omega

set_option maxHeartbeats 1000000 in
/-- A genuine occurrence injection from concatenated local blocks into
the product of the actual outer visit indices and a local offset domain. -/
def blockCode (bs : List Nat) (B : Nat) (hb : ∀ b ∈ bs, b ≤ B) :
    Fin bs.sum → Fin bs.length × Fin B :=
  fun j =>
    ⟨⟨(blockAddress bs j.val).1,(blockAddress_bounds bs B j.val hb j.isLt).1⟩,
     ⟨(blockAddress bs j.val).2,(blockAddress_bounds bs B j.val hb j.isLt).2⟩⟩

set_option maxHeartbeats 1000000 in
theorem blockCode_injective (bs : List Nat) (B : Nat)
    (hb : ∀ b ∈ bs, b ≤ B) : Function.Injective (blockCode bs B hb) := by
  intro i j h
  apply Fin.ext
  apply blockAddress_injective bs i.val j.val i.isLt j.isLt
  apply Prod.ext
  · exact congrArg (fun p : Fin bs.length × Fin B => p.1.val) h
  · exact congrArg (fun p : Fin bs.length × Fin B => p.2.val) h

/-- Explicit mixed-radix packing of the block and local offset.
Unlike Fintype.equivFin this selects no arbitrary finite enumeration. -/
def packOccurrence {m n : Nat} (p : Fin m × Fin n) : Fin (m*n) :=
  ⟨p.1.val*n+p.2.val, by
    have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at hm
    have hn := p.2.isLt
    omega⟩

theorem packOccurrence_injective {m n : Nat} :
    Function.Injective (@packOccurrence m n) := by
  intro p q h
  have he : p.1.val*n+p.2.val = q.1.val*n+q.2.val :=
    congrArg Fin.val h
  have hp := p.2.isLt
  have hq := q.2.isLt
  have hfirst : p.1.val = q.1.val := by
    by_cases hl : p.1.val < q.1.val
    · have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at hm
      omega
    · by_cases hr : q.1.val < p.1.val
      · have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul] at hm
        omega
      · omega
  have hsecond : p.2.val = q.2.val := by
    rw [hfirst] at he
    omega
  exact Prod.ext (Fin.ext hfirst) (Fin.ext hsecond)

/-- Flatten the explicit block/offset injection into a finite ordinal. -/
theorem occurrenceBlockInjection (bs : List Nat) (B N T : Nat)
    (hb : ∀ b ∈ bs, b ≤ B) (hlen : bs.length = N) (hT : T = bs.sum) :
    ∃ code : Fin T → Fin (N*B), Function.Injective code := by
  let hcap := congrArg (fun n => n*B) hlen
  exact ⟨fun i => Fin.cast hcap (packOccurrence (blockCode bs B hb (Fin.cast hT i))),
    (Fin.cast_injective hcap).comp
      (packOccurrence_injective.comp
        ((blockCode_injective bs B hb).comp (Fin.cast_injective hT)))⟩

set_option maxHeartbeats 1000000 in
/-- Count the composed address space, including controller handoffs.
This uses the explicit block/offset injection rather than a bound
obtained from a preexisting runtime theorem. -/
theorem blockCount_le (bs : List Nat) (B : Nat) (hb : ∀ b ∈ bs, b ≤ B) :
    bs.sum ≤ bs.length*B := by
  simpa only [Fintype.card_fin,Fintype.card_prod] using
    Fintype.card_le_of_injective (blockCode bs B hb) (blockCode_injective bs B hb)

#print axioms foldWhile_trace_body
#print axioms foldWhile_exactTrace
#print axioms blockAddress_injective
#print axioms blockCode_injective
#print axioms blockCount_le
end GIR.Complexity.ExecutionInjection
