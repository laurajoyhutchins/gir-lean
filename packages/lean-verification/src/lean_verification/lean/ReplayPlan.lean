import Lean.Data.Json
import Std
open Lean

namespace LeanVerification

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

/-- The graph is represented as a finite list of nodes and prerequisites.
Duplicate nodes and missing prerequisites are rejected before scheduling. -/
def distinctKeys (steps : List Step) : Bool :=
  let keys := steps.map Prod.fst
  (Std.HashSet.ofList keys).size == keys.length

private def topoLoop : Nat → List Step → List Step → Except String (List Step)
  | 0, done, pending => if pending.isEmpty then .ok done else .error "cyclic graph"
  | fuel + 1, done, pending => do
    if pending.isEmpty then return done
    let known := Std.HashSet.ofList (done.map Prod.fst)
    let (ready, rest) := pending.partition fun s => s.2.all (fun d => decide (d ∈ known))
    if ready.isEmpty then throw "cyclic graph or missing prerequisite"
    topoLoop fuel (done ++ ready) rest

/-- A deterministic checked order. The independent order checker is retained
as a postcondition, so scheduler bugs cannot authorize an invalid order. -/
def topological (steps : List Step) : Except String (List Step) := do
  unless distinctKeys steps do throw "duplicate graph node"
  let result ← topoLoop steps.length [] steps
  unless checkOrder [] result && result.length == steps.length do
    throw "invalid topological order"
  return result

def dirtyStep (dirty : List String) (step : Step) : List String :=
  if step.2.any (fun d => decide (d ∈ dirty)) then step.1 :: dirty else dirty

def invalidate (dirty : List String) (steps : List Step) : List String :=
  steps.foldl dirtyStep dirty

theorem dirtyStep_preserves (dirty : List String) (s : Step) (k : String)
    (h : k ∈ dirty) : k ∈ dirtyStep dirty s := by
  unfold dirtyStep
  split <;> simp_all

theorem dirtyStep_marks (dirty : List String) (s : Step) (d : String)
    (hd : d ∈ s.2) (h : d ∈ dirty) : s.1 ∈ dirtyStep dirty s := by
  have ha : s.2.any (fun x => decide (x ∈ dirty)) = true := by
    exact List.any_eq_true.mpr ⟨d, hd, by simp [h]⟩
  simp [dirtyStep, ha]

theorem invalidate_preserves (dirty : List String) (steps : List Step)
    (k : String) (h : k ∈ dirty) : k ∈ invalidate dirty steps := by
  induction steps generalizing dirty with
  | nil => exact h
  | cons s rest ih =>
    change k ∈ invalidate (dirtyStep dirty s) rest
    exact ih (dirtyStep dirty s) (dirtyStep_preserves dirty s k h)

/-- Every dependency edge encountered with a dirty prerequisite marks its
consumer, which remains dirty through all subsequent steps. -/
theorem invalidate_edge (dirty : List String) (s : Step) (rest : List Step)
    (d : String) (hd : d ∈ s.2) (h : d ∈ dirty) :
    s.1 ∈ invalidate dirty (s :: rest) := by
  change s.1 ∈ invalidate (dirtyStep dirty s) rest
  exact invalidate_preserves _ _ _ (dirtyStep_marks dirty s d hd h)

def isDigest (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c =>
    decide (('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')))

structure Receipt where
  schema : Nat
  key : String
  kind : String
  name : String
  files : List (String × String)
  deriving Repr

/-- Pure metadata validation. Payload bytes still require independent hashing
and filesystem validation; this is deliberately not a proof of SHA-256. -/
def validReceipt (expectedSchema : Nat) (r : Receipt) (key kind name : String)
    (required allowed : List String) : Bool :=
  let filenames := r.files.map Prod.fst
  r.schema == expectedSchema && r.key == key && r.kind == kind && r.name == name &&
  required.all (fun f => decide (f ∈ filenames)) &&
  filenames.all (fun f => decide (f ∈ allowed)) &&
  r.files.all (fun f => isDigest f.2)

private def readList (j : Json) (k : String) : Except String (List String) := do
  let a ← (← j.getObjVal? k).getArr?
  a.toList.mapM Json.getStr?

private def readSteps (j : Json) : Except String (List Step) := do
  let rows ← (← j.getObjVal? "trace").getArr?
  rows.toList.mapM fun row => do
    let key ← (← row.getObjVal? "key").getStr?
    let deps ← readList row "deps"
    return (key, deps)

private def readReceipt (j : Json) : Except String Receipt := do
  let obj ← j.getObj?
  unless obj.toList.length == 4 do throw "unexpected receipt fields"
  let schema ← (← j.getObjVal? "schema").getNat?
  let kind ← (← j.getObjVal? "kind").getStr?
  let subject ← j.getObjVal? "subject"
  let evidence ← j.getObjVal? "evidence"
  unless (← subject.getObj?).toList.length == 2 do throw "unexpected subject fields"
  unless (← evidence.getObj?).toList.length == 1 do throw "unexpected evidence fields"
  let key ← (← subject.getObjVal? "key").getStr?
  let name ← (← subject.getObjVal? "name").getStr?
  let files ← (← evidence.getObjVal? "files").getObj?
  let entries ← files.toList.mapM fun (f, v) => do return (f, ← v.getStr?)
  return ⟨schema, key, kind, name, entries⟩

/-- One protocol shared by the interpreted transition driver and the native
executable. Default operation preserves the existing qualification interface. -/
def dispatch (j : Json) : Except String Json := do
  let operation ← match j.getObjVal? "operation" with
    | .ok v => v.getStr?
    | .error _ => pure "plan"
  match operation with
  | "plan" =>
    let required ← readList j "required"
    let receipts ← readList j "receipts"
    if let .ok _ := j.getObjVal? "trace" then
      let steps ← readSteps j
      if steps.map Prod.fst != required || !distinctKeys steps || !checkOrder [] steps then
        throw "invalid dependency-ordered verification trace"
    return toJson (plan required receipts)
  | "topological" =>
    let steps ← topological (← readSteps j)
    return toJson (steps.map Prod.fst)
  | "invalidate" =>
    let steps ← topological (← readSteps j)
    let changed ← readList j "changed"
    let keys := steps.map Prod.fst
    unless changed.all (fun k => decide (k ∈ keys)) do throw "unknown changed node"
    let dirty := Std.HashSet.ofList (invalidate changed steps)
    return toJson (keys.filter (fun k => decide (k ∈ dirty)))
  | "receipt" =>
    -- The host's canonical codec supplies the expected schema. The native
    -- metadata check cannot itself authorize reuse of filesystem artifacts.
    let expectedSchema ← (← j.getObjVal? "expected_schema").getNat?
    let key ← (← j.getObjVal? "key").getStr?
    let kind ← (← j.getObjVal? "kind").getStr?
    let name ← (← j.getObjVal? "name").getStr?
    let required ← readList j "required"
    let allowed ← readList j "allowed"
    let payload ← j.getObjVal? "meta"
    match readReceipt payload with
    | .error _ => return toJson false
    | .ok r => return toJson (validReceipt expectedSchema r key kind name required allowed)
  | _ => throw "unknown verification operation"

def run : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let result := (Json.parse line).bind dispatch
  match result with
  | .error e => throw (IO.userError e)
  | .ok value => IO.println value.compress

end LeanVerification

def main : IO Unit := LeanVerification.run
