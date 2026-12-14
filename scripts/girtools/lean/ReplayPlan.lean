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

private def readList (j : Json) (k : String) : Except String (List String) := do
  let a ← (← j.getObjVal? k).getArr?
  a.toList.mapM Json.getStr?

def run : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let result : Except String (List String) := do
    let j ← Json.parse line
    return plan (← readList j "required") (← readList j "receipts")
  match result with
  | .error e => throw (IO.userError e)
  | .ok xs => IO.println (toJson xs).compress

end GIRReplay

def main : IO Unit := GIRReplay.run
