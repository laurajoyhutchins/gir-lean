import Lean.Data.Json
import Std
open Lean

namespace GIRReplay

def plan (required receipts : List String) : List String :=
  let bank := Std.HashSet.ofList receipts
  required.filter fun k => decide (k ∉ bank)

theorem mem_plan (required receipts : List String) (k : String) :
    k ∈ plan required receipts ↔ k ∈ required ∧ k ∉ receipts := by
  simp [plan, Std.HashSet.mem_ofList]

def Sufficient (required receipts alternative : List String) : Prop :=
  ∀ k ∈ required, k ∈ receipts ∨ k ∈ alternative

theorem plan_sufficient (required receipts : List String) :
    Sufficient required receipts (plan required receipts) := by
  intro k hk
  by_cases h : k ∈ receipts
  · exact Or.inl h
  · exact Or.inr ((mem_plan required receipts k).2 ⟨hk, h⟩)

theorem plan_minimal {required receipts alternative : List String}
    (h : Sufficient required receipts alternative) :
    ∀ k ∈ plan required receipts, k ∈ alternative := by
  intro k hk
  obtain ⟨hr, hn⟩ := (mem_plan required receipts k).1 hk
  exact (h k hr).resolve_left hn

/-- Combining independent receipt banks removes exactly the obligations
removed by applying both banks in sequence. -/
theorem plan_append (required left right : List String) :
    plan required (left ++ right) = plan (plan required left) right := by
  simp [plan, Std.HashSet.mem_ofList, List.filter_filter, Bool.and_comm]

/-- A dependency-ordered obligation trace. The keys identify complete inputs;
    the theorem is conditional on sound evidence and checking procedures. -/
abbrev Step := String × List String

def ordered (known : List String) : List Step → Prop
  | [] => True
  | (k, deps) :: rest => (∀ d ∈ deps, d ∈ known) ∧ ordered (k :: known) rest

def checkOrder (known : List String) : List Step → Bool
  | [] => true
  | (k, deps) :: rest =>
      deps.all (fun d => decide (d ∈ known)) && checkOrder (k :: known) rest

theorem checkOrder_correct (known : List String) (steps : List Step) :
    checkOrder known steps = true ↔ ordered known steps := by
  induction steps generalizing known with
  | nil => simp [checkOrder, ordered]
  | cons step rest ih =>
    rcases step with ⟨k, deps⟩
    simp [checkOrder, ordered, List.all_eq_true, ih]

theorem ordered_sound {Qualified : String → Prop} (known : List String)
    (steps : List Step) (h : ordered known steps)
    (initial : ∀ k ∈ known, Qualified k)
    (sound : ∀ s ∈ steps, (∀ d ∈ s.2, Qualified d) → Qualified s.1) :
    ∀ s ∈ steps, Qualified s.1 := by
  induction steps generalizing known with
  | nil => simp
  | cons step rest ih =>
    rcases step with ⟨k, deps⟩
    change (∀ d ∈ deps, d ∈ known) ∧ ordered (k :: known) rest at h
    have hk : Qualified k :=
      sound (k, deps) List.mem_cons_self (fun d hd => initial d (h.1 d hd))
    intro s hs
    rcases List.mem_cons.mp hs with heq | hrest
    · subst s
      exact hk
    · apply ih (k :: known) h.2
      · intro d hd
        rcases List.mem_cons.mp hd with heq | hd
        · subst d
          exact hk
        · exact initial d hd
      · intro t ht
        exact sound t (List.mem_cons_of_mem _ ht)
      · exact hrest

/-- Exact-key reuse and fresh checks together qualify a dependency-ordered
    trace. No claim is made here about the soundness of hash construction,
    filesystem observations, or a particular obligation implementation. -/
theorem qualification_sound {Qualified : String → Prop} (steps : List Step)
    (receipts : List String) (h : checkOrder [] steps = true)
    (reuse : ∀ k ∈ receipts, Qualified k)
    (fresh : ∀ s ∈ steps, s.1 ∈ plan (steps.map Prod.fst) receipts →
      (∀ d ∈ s.2, Qualified d) → Qualified s.1) :
    ∀ s ∈ steps, Qualified s.1 := by
  refine ordered_sound (Qualified := Qualified) [] steps
    ((checkOrder_correct [] steps).1 h) ?_ ?_
  · intro k hk
    simp at hk
  · intro s hs hd
    have hm : s.1 ∈ steps.map Prod.fst := List.mem_map_of_mem hs
    rcases plan_sufficient (steps.map Prod.fst) receipts s.1 hm with hr | hf
    · exact reuse s.1 hr
    · exact fresh s hs hf hd

private def readList (j : Json) (k : String) : Except String (List String) := do
  let a ← (← j.getObjVal? k).getArr?
  a.toList.mapM Json.getStr?

def run : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let result : Except String (List String) := do
    let j ← Json.parse line
    let required ← readList j "required"
    let receipts ← readList j "receipts"
    if let .ok trace := j.getObjVal? "trace" then
      let rows ← trace.getArr?
      let steps ← rows.toList.mapM fun row => do
        let key ← (← row.getObjVal? "key").getStr?
        let deps ← readList row "deps"
        return (key, deps)
      if steps.map Prod.fst != required || !checkOrder [] steps then
        throw "invalid dependency-ordered verification trace"
    return plan required receipts
  match result with
  | .error e => throw (IO.userError e)
  | .ok xs => IO.println (toJson xs).compress

end GIRReplay

def main : IO Unit := GIRReplay.run
