import Lean.Data.Json
import Lean.Elab.Import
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

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def unicodeEscape (n : Nat) : String :=
  "\\u" ++ String.ofList ([4096, 256, 16, 1].map fun d => hexDigit (n / d % 16))

private def escapedChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n == 8 then "\\b"
    else if n == 12 then "\\f"
    else if n < 32 || n ≥ 127 then
      if n ≤ 65535 then unicodeEscape n
      else unicodeEscape (55296 + (n - 65536) / 1024) ++
        unicodeEscape (56320 + (n - 65536) % 1024)
    else String.singleton c

private def quoteIdentity (s : String) : String :=
  "\"" ++ String.join (s.toList.map escapedChar) ++ "\""

/-- Canonical JSON for the evidence domain: strings (including Unicode),
containers, booleans, null and exact integers. Floating-point values are
not part of the evidence schema. Object keys are sorted by Lean's tree map. -/
private partial def canonicalIdentity (value : Json) : Except String String := do
  match value with
  | .str s => return quoteIdentity s
  | .bool b => return if b then "true" else "false"
  | .null => return "null"
  | .num _ =>
    let n ← value.getInt?
    unless value.compress == toString n do throw "nonintegral identity encoding"
    return toString n
  | .arr xs =>
    let parts ← xs.toList.mapM canonicalIdentity
    return "[" ++ ",".intercalate parts ++ "]"
  | .obj xs =>
    let parts ← xs.toList.mapM fun (k, v) => do
      return quoteIdentity k ++ ":" ++ (← canonicalIdentity v)
    return "{" ++ ",".intercalate parts ++ "}"

-- Persisted receipts use the canonical host envelope; old receipts are cache misses.
def receiptSchema : Nat := 3

structure Receipt where
  schema : Nat
  key : String
  kind : String
  name : String
  files : List (String × String)
  deriving Repr

/-- Pure metadata validation. Payload bytes still require independent hashing
and filesystem validation; this is deliberately not a proof of SHA-256. -/
def validReceipt (r : Receipt) (key kind name : String)
    (required allowed : List String) : Bool :=
  let filenames := r.files.map Prod.fst
  r.schema == receiptSchema && r.key == key && r.kind == kind && r.name == name &&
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

private def readReceipt (j : Json) (embedded : Bool := false) : Except String Receipt := do
  let obj ← j.getObj?
  unless obj.toList.length == 4 do throw "unexpected receipt fields"
  let schema ← (← j.getObjVal? "schema").getNat?
  let kind ← (← j.getObjVal? "kind").getStr?
  let subject ← j.getObjVal? "subject"
  let evidence ← j.getObjVal? "evidence"
  unless (← subject.getObj?).toList.length == 2 do throw "unexpected subject fields"
  unless (← evidence.getObj?).toList.length == (if embedded then 2 else 1) do
    throw "unexpected evidence fields"
  if embedded then
    let _ ← evidence.getObjVal? "data"
    pure ()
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
    let expectedSchema ← (← j.getObjVal? "expected_schema").getNat?
    unless expectedSchema == receiptSchema do return toJson false
    let key ← (← j.getObjVal? "key").getStr?
    let kind ← (← j.getObjVal? "kind").getStr?
    let name ← (← j.getObjVal? "name").getStr?
    let required ← readList j "required"
    let allowed ← readList j "allowed"
    let payload ← j.getObjVal? "meta"
    match readReceipt payload with
    | .error _ => return toJson false
    | .ok r => return toJson (validReceipt r key kind name required allowed)
  | _ => throw "unknown verification operation"

/-! Native on-disk evidence operations. The caller is responsible for only
publishing after qualification. Banks and their parent directories are trusted
and must not have concurrent writers. A missing or corrupt entry is a miss. -/

private def checked {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok x => pure x
  | .error e => throw (IO.userError e)

private def field (j : Json) (k : String) : IO String :=
  checked ((j.getObjVal? k).bind Json.getStr?)

private def safeFilename (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && s != "receipt.json" &&
    s.toList.all (fun c => decide (c != '/' ∧ c != '\\' ∧ c != Char.ofNat 0))

private def requireType (p : System.FilePath) (kind : IO.FS.FileType) : IO Unit := do
  unless (← p.symlinkMetadata).type == kind do
    throw (IO.userError s!"unexpected evidence file type: {p}")

private def runUtility (cmd : String) (args : Array String) : IO String := do
  let result ← IO.Process.output {cmd, args}
  unless result.exitCode == 0 do
    throw (IO.userError s!"{cmd} failed: {result.stderr}")
  return result.stdout

/-- SHA-256 is supplied by the system utility, not Lean's noncryptographic
hash function. No shell is involved; file names are passed as arguments. -/
def fileDigest (p : System.FilePath) : IO String := do
  requireType p .file
  let output ← runUtility "sha256sum" #["--zero", "--", p.toString]
  let hash := String.ofList (output.toList.take 64)
  unless isDigest hash do throw (IO.userError "invalid SHA-256 utility output")
  return hash

private def copyPayload (source destination : System.FilePath) : IO Unit := do
  requireType source .file
  let input ← IO.FS.Handle.mk source .read
  let output ← IO.FS.Handle.mk destination .write
  repeat
    let bytes ← input.read 65536
    if bytes.isEmpty then break
    output.write bytes
  output.flush

private def filesJson (files : List (String × String)) : Json :=
  Json.mkObj (files.map fun (n, h) => (n, toJson h))

private def receiptJson (r : Receipt) (data : Option Json := none) : Json :=
  Json.mkObj [("schema", toJson r.schema), ("kind", toJson r.kind),
    ("subject", Json.mkObj [("key", toJson r.key), ("name", toJson r.name)]),
    ("evidence", Json.mkObj (("files", filesJson r.files) ::
      (match data with | none => [] | some v => [("data", v)])))]

structure EvidenceRequest where
  bank : System.FilePath
  key : String
  kind : String
  name : String
  required : List String
  allowed : List String

private def readEvidenceRequest (j : Json) : IO EvidenceRequest := do
  let bank : System.FilePath := ⟨← field j "bank"⟩
  let key ← field j "key"
  unless isDigest key do throw (IO.userError "invalid evidence key")
  let kind ← field j "kind"
  let name ← field j "name"
  let required ← checked (readList j "required")
  let allowed ← checked (readList j "allowed")
  unless (required ++ allowed).all safeFilename do
    throw (IO.userError "invalid evidence payload name")
  return ⟨bank, key, kind, name, required, allowed⟩

/-- Validate the directory, exact inventory, receipt and every payload digest.
No unchecked file is returned as reusable evidence. -/
def lookupEvidence (req : EvidenceRequest) : IO (Option Receipt) := do
  try
    let entry := req.bank / req.key
    requireType entry .dir
    let receiptPath := entry / "receipt.json"
    requireType receiptPath .file
    let raw ← IO.FS.readFile receiptPath
    let parsed ← checked (Json.parse raw)
    let encoded ← checked (canonicalIdentity parsed)
    -- Re-encoding rejects duplicate keys and ambiguous noncanonical bytes.
    unless raw == encoded ++ "\n" do return none
    let r ← checked (readReceipt parsed)
    unless validReceipt r req.key req.kind req.name req.required req.allowed do
      return none
    let filenames := r.files.map Prod.fst
    unless filenames.all safeFilename do return none
    let actual := (← entry.readDir).toList.map (·.fileName)
    let expected := "receipt.json" :: filenames
    unless actual.length == expected.length &&
        actual.all (fun f => decide (f ∈ expected)) do return none
    for (name, hash) in r.files do
      unless (← fileDigest (entry / name)) == hash do return none
    return some r
  catch _ => return none

private def removeEntry (p : System.FilePath) : IO Unit := do
  let info ← try some <$> p.symlinkMetadata catch _ => pure none
  if let some info := info then
    if info.type == .dir then IO.FS.removeDirAll p
    else IO.FS.removeFile p

/-- Stage all bytes inside the writable bank, then rename into place.
A failed stage cannot replace an existing entry. If interrupted during
replacement, the missing entry must be qualified again. -/
def publishEvidence (req : EvidenceRequest)
    (payloads : List (String × System.FilePath)) : IO Receipt := do
  let names := payloads.map Prod.fst
  unless names.all safeFilename &&
      (Std.HashSet.ofList names).size == names.length &&
      req.required.all (fun n => decide (n ∈ names)) &&
      names.all (fun n => decide (n ∈ req.allowed)) do
    throw (IO.userError "invalid evidence payload inventory")
  IO.FS.createDirAll req.bank
  let temp ← runUtility "mktemp" #["-d", "--", (req.bank / ".stage-XXXXXXXX").toString]
  let stage : System.FilePath := ⟨String.ofList (temp.toList.reverse.dropWhile (· == '\n') |>.reverse)⟩
  try
    let mut files := []
    for (name, source) in payloads do
      let dest := stage / name
      copyPayload source dest
      files := (name, ← fileDigest dest) :: files
    let receipt : Receipt := ⟨receiptSchema, req.key, req.kind, req.name, files.reverse⟩
    let encoded ← checked (canonicalIdentity (receiptJson receipt))
    IO.FS.writeFile (stage / "receipt.json") (encoded ++ "\n")
    let target := req.bank / req.key
    removeEntry target
    IO.FS.rename stage target
    return receipt
  finally
    removeEntry stage

/-- Restore only an entry whose current receipt still matches the previously
observed hashes. Independently hash the copied bytes before success. -/
def restoreEvidence (req : EvidenceRequest) (expected : Json)
    (destination : System.FilePath) : IO Unit := do
  let some r ← lookupEvidence req | throw (IO.userError "missing or corrupt restore evidence")
  unless (filesJson r.files).compress == expected.compress do
    throw (IO.userError "receipt changed before restore")
  IO.FS.createDirAll destination
  requireType destination .dir
  for (name, hash) in r.files do
    let dest := destination / name
    let occupied ← try
      let _ ← dest.symlinkMetadata
      pure true
    catch _ => pure false
    if occupied then
      throw (IO.userError "restore destination already exists")
    copyPayload (req.bank / req.key / name) dest
    unless (← fileDigest dest) == hash do
      throw (IO.userError "replay artifact changed during restore")

/-! Bounded native replay scheduler. Each job is either a fresh kernel
process or a checked artifact restore. No dependent is released before all
its prerequisites complete successfully. -/

structure ReplayJob where
  step : Step
  weight : Nat
  action : IO String

def readyJob (known : List String) (step : Step) : Bool :=
  step.2.all (fun d => decide (d ∈ known))

theorem readyJob_correct (known : List String) (s : Step) :
    readyJob known s = true ↔ ∀ d ∈ s.2, d ∈ known := by
  simp [readyJob, List.all_eq_true]

private def badOutput (output : String) : Bool :=
  let containsText := fun (needle : String) => (output.splitOn needle).length > 1
  containsText "sorryAx" || containsText "PANIC" || containsText "invalid index" ||
    (output.splitOn "\n").any (fun line =>
      (line.splitOn "declaration uses").length > 1 && (line.splitOn "sorry").length > 1)

private def freshReplay (j : Json) (env : Array (String × Option String) := #[])
    (cwd : Option System.FilePath := none) : IO String := do
  let source ← field j "source"
  let sourceRoot ← field j "source_root"
  let options ← checked (readList j "options")
  let target : System.FilePath := ⟨← field j "target"⟩
  if let some parent := target.parent then IO.FS.createDirAll parent
  let result ← IO.Process.output {
    cmd := "lean"
    env := env
    cwd := cwd
    args := (#["--root=" ++ sourceRoot] ++ options.toArray ++ #["-o", target.toString, source]) }
  let output := result.stdout ++ result.stderr
  unless result.exitCode == 0 && !badOutput output do
    throw (IO.userError s!"fresh kernel replay failed: {source}\n{output}")
  requireType target .file
  return output

private def readReplayJob (j : Json) : IO ReplayJob := do
  let key ← field j "key"
  let deps ← checked (readList j "deps")
  let weight ← checked ((j.getObjVal? "weight").bind Json.getNat?)
  let mode ← field j "mode"
  let action : IO String ← match mode with
    | "fresh" => pure (freshReplay j)
    | "restore" => do
      let req ← readEvidenceRequest (Json.mkObj
        (("key", toJson (← field j "receipt_key")) ::
          (← checked j.getObj?).toList.filter (fun p => p.1 != "key")))
      let files ← checked (j.getObjVal? "files")
      let destination : System.FilePath := ⟨← field j "destination"⟩
      pure (do
        restoreEvidence req files destination
        return "")
    | _ => throw (IO.userError "unknown replay job mode")
  return ⟨(key, deps), weight, action⟩

private abbrev RunningJob := Task (Except IO.Error (String × String))

private def drainJobs (running : List RunningJob) : IO Unit := do
  for t in running do
    let _ ← IO.wait t

/-- Longest downstream path using the observed weights. This affects only
priority, never eligibility or qualification. -/
private def prioritized (jobs : List ReplayJob) (order : List Step) : List ReplayJob := Id.run do
  let table := Std.HashMap.ofList (jobs.map fun j => (j.step.1, j))
  let mut tails : Std.HashMap String Nat := {}
  let mut scores : Std.HashMap String Nat := {}
  for step in order.reverse do
    if let some job := table[step.1]? then
      let score := job.weight + tails.getD step.1 0
      scores := scores.insert step.1 score
      for dep in step.2 do
        tails := tails.insert dep (max (tails.getD dep 0) score)
  return jobs.mergeSort fun a b =>
    let x := scores.getD a.step.1 0
    let y := scores.getD b.step.1 0
    if x == y then a.step.1 ≤ b.step.1 else x ≥ y

/-- Wait for a finished job, then observe all other already finished jobs.
On failure, drain outstanding work and never dispatch a new dependent. -/
private def awaitJobs (running : List RunningJob) :
    IO (List (String × String) × List RunningJob) := do
  match running with
  | [] => throw (IO.userError "replay scheduler stalled")
  | t :: ts =>
    let (first, rest) ← IO.waitAny' (t :: ts)
    let mut completed := [first]
    let mut active := []
    for task in rest do
      if ← IO.hasFinished task then
        completed := (← IO.wait task) :: completed
      else
        active := task :: active
    let mut successful := []
    for result in completed do
      match result with
      | .ok v => successful := v :: successful
      | .error e =>
        drainJobs active
        throw e
    return (successful, active)

def runReplay (jobs : List ReplayJob) (limit : Nat) : IO (List String) := do
  if limit == 0 then throw (IO.userError "replay worker count must be positive")
  let order ← checked (topological (jobs.map (·.step)))
  let mut pending := prioritized jobs order
  let mut running : List RunningJob := []
  let mut known : List String := []
  while !pending.isEmpty || !running.isEmpty do
    while running.length < limit do
      let some job := pending.find? (fun j => readyJob known j.step) | break
      pending := pending.filter (fun j => j.step.1 != job.step.1)
      IO.eprintln s!"Starting native replay: {job.step.1}"
      let task ← IO.asTask (do
        let log ← job.action
        return (job.step.1, log)) Task.Priority.dedicated
      running := task :: running
    let (completed, active) ← awaitJobs running
    running := active
    for (name, log) in completed do
      if !log.isEmpty then IO.eprintln log
      IO.eprintln s!"Completed native replay: {name}"
      known := name :: known
  let completed := known.reverse
  let byName := Std.HashMap.ofList order
  let steps := completed.map fun n => (n, byName.getD n [])
  unless checkOrder [] steps && completed.length == order.length do
    throw (IO.userError "invalid completed replay trace")
  return completed


/-! Source inventory and import parsing. Scope selection remains a policy of
the caller; the native observer does not infer mathematical acceptance roots. -/

private def nulFields (text : String) : List String :=
  (text.splitOn (String.singleton (Char.ofNat 0))).filter (! ·.isEmpty)

private def gitOutput (root : System.FilePath) (args : Array String) : IO String := do
  let result ← IO.Process.output {cmd := "git", args, cwd := some root}
  unless result.exitCode == 0 do
    throw (IO.userError s!"git inventory failed: {result.stderr}")
  return result.stdout

private def safeRelative (name : String) : Bool :=
  !name.isEmpty && !(System.FilePath.mk name).isAbsolute &&
    (name.splitOn "/").all (fun n => !n.isEmpty && n != "." && n != "..") &&
    !name.contains (Char.ofNat 0)

private partial def walkInputs (root : System.FilePath) (relativeDir : String)
    (skip : List String) : IO (List String) := do
  let directory := if relativeDir.isEmpty then root else root / relativeDir
  let mut files := []
  for entry in ← directory.readDir do
    let name := entry.fileName
    let relative := if relativeDir.isEmpty then name else relativeDir ++ "/" ++ name
    let kind := (← entry.path.symlinkMetadata).type
    if kind == .dir then
      unless skip.contains name do
        files := files ++ (← walkInputs root relative skip)
    else if kind == .symlink then
      -- Reject redirected directories; selected files are checked separately.
      if ← entry.path.isDir then
        unless skip.contains name do
          throw (IO.userError s!"symlink in verification input tree: {relative}")
      else
        files := relative :: files
    else
      files := relative :: files
  return files

def observeInventory (root : System.FilePath) (hosted : Bool)
    (skip : List String) : IO Json := do
  requireType root .dir
  let dirty ← if hosted then
    gitOutput root #["status", "--porcelain", "--untracked-files=all", "-z"]
  else
    gitOutput root #["ls-files", "--others", "--exclude-standard", "-z"]
  unless dirty.isEmpty do
    throw (IO.userError "checkout contains uncommitted or untracked verification inputs")
  let tracked := nulFields (← gitOutput root #["ls-files", "-z"])
  unless tracked.all safeRelative do throw (IO.userError "invalid tracked input path")
  let inventory ← walkInputs root "" skip
  return Json.mkObj [("tracked", toJson tracked), ("inventory", toJson inventory)]

/-- Hash in batches to avoid a subprocess per source file. The canonical
path and ordinary-file checks precede hashing. The utility must return
exactly one digest for each supplied path, in argument order. -/
def captureHashes (root : System.FilePath) (paths : List String) : IO Json := do
  requireType root .dir
  let mut pending := paths
  let mut records := []
  while !pending.isEmpty do
    let batch := pending.take 128
    pending := pending.drop 128
    let mut absolute := []
    for name in batch do
      unless safeRelative name do throw (IO.userError "invalid input path")
      let p := root / name
      requireType p .file
      unless (← IO.FS.realPath p) == p do
        throw (IO.userError s!"redirected verification input: {p}")
      absolute := absolute ++ [p.toString]
    let result ← runUtility "sha256sum" (#["--zero", "--"] ++ absolute.toArray)
    let fields := nulFields result
    unless fields.length == batch.length do
      throw (IO.userError "incomplete file digest inventory")
    for (name, (path, field)) in batch.zip (absolute.zip fields) do
      let hash := String.ofList (field.toList.take 64)
      unless isDigest hash && field == hash ++ "  " ++ path do
        throw (IO.userError "invalid file digest inventory")
      records := (name, toJson hash) :: records
  return Json.mkObj records

/-- Parse the actual captured text using Lean's grammar. Header-only
classification is conservative: module mode, prelude, and any remaining
command (including documentation commands) require normal qualification. -/
def parseHeaders (rows : Array Json) (details := false) : IO Json := do
  let mut result := []
  for row in rows do
    let name ← field row "name"
    let source ← field row "source"
    let ctx := Lean.Parser.mkInputContext source name
    let (header, ps, messages) ← Lean.Parser.parseHeader ctx
    if messages.hasErrors then
      for msg in messages.toList do
        IO.eprintln (← msg.toString)
      throw (IO.userError s!"invalid Lean import header: {name}")
    let imports := (Lean.Elab.HeaderSyntax.imports header (includeInit := false)).map
      (fun i => i.module.toString)
    let umbrella := ctx.atEnd ps.pos && !Lean.Elab.HeaderSyntax.isModule header &&
      header.raw[1].isNone
    let value := if details then Json.mkObj [
      ("imports", toJson imports), ("umbrella", toJson umbrella)] else toJson imports
    result := (name, value) :: result
  return Json.mkObj result

/-! External package preparation and compiled header inspection. The
existing host retains the portable evidence key encoding and stat memo. -/

private def asciiDigit (c : Char) : Bool := decide ('0' ≤ c ∧ c ≤ '9')
private def asciiLetter (c : Char) : Bool :=
  decide (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))
private def validPackageName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => asciiDigit c || asciiLetter c || c == '_' || c == '-')
private def validRevision (s : String) : Bool :=
  s.length == 40 && s.toList.all (fun c => asciiDigit c || decide ('a' ≤ c ∧ c ≤ 'f'))
private def validModuleName (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: cs => (asciiLetter c || c == '_') &&
      cs.all (fun d => asciiLetter d || asciiDigit d || d == '_')

/-- Observe pinned package worktrees with the same JSON record shape as
the host. Reject unexpected checkout locations before invoking Git. -/
def observePackages (root : System.FilePath) : IO Json := do
  let lock ← checked (Json.parse (← IO.FS.readFile (root / "lake-manifest.json")))
  unless (← field lock "packagesDir") == ".lake/packages" do
    throw (IO.userError "unexpected Lake package directory")
  let packages ← checked ((lock.getObjVal? "packages").bind Json.getArr?)
  let mut seen : Std.HashSet String := {}
  let mut results := []
  for pkg in packages do
    let name ← field pkg "name"
    let rev ← field pkg "rev"
    unless (← field pkg "type") == "git" && validPackageName name && !seen.contains name &&
        validRevision rev do throw (IO.userError s!"unsupported or unpinned dependency: {name}")
    seen := seen.insert name
    let path := root / ".lake/packages" / name
    requireType path .dir
    unless (← IO.FS.realPath path) == path do
      throw (IO.userError s!"redirected package checkout: {name}")
    let status ← gitOutput path #["status", "--porcelain=v2", "--branch", "--untracked-files=no"]
    let lines := (status.splitOn "\n").filter (! ·.isEmpty)
    let heads := lines.filterMap fun line =>
      if line.startsWith "# branch.oid " then
        some (String.ofList (line.toList.drop 13))
      else none
    let [head] := heads | throw (IO.userError s!"missing dependency HEAD: {name}")
    let actualRoot ← gitOutput path #["rev-parse", "--show-toplevel"]
    let own := actualRoot == path.toString ++ "\n"
    let clean := lines.all (·.startsWith "# ")
    results := (name, Json.mkObj [("expected", toJson rev), ("head", toJson head),
      ("own_worktree", toJson own), ("clean", toJson clean), ("package", pkg)]) :: results
  return Json.mkObj results

/-- Invoke the actual pinned Lake tool, without a shell or an inferred target. -/
def prepareExternal (root : System.FilePath) (roots : List String) : IO Unit := do
  unless roots.all validModuleName do throw (IO.userError "invalid external root")
  unless roots.isEmpty do
    let args := #["--rehash", "build"] ++ (roots.map (fun n => "+" ++ n ++ ":olean")).toArray
    let output ← IO.Process.output { cmd := "lake", cwd := some root, args := args }
    if !output.stdout.isEmpty then IO.eprintln output.stdout
    if !output.stderr.isEmpty then IO.eprintln output.stderr
    unless output.exitCode == 0 do throw (IO.userError "external Lake preparation failed")

/-- Use the pinned Lean path resolver and compiled module reader directly.
Do not elaborate package source to infer external imports. -/
def compiledHeaders (names search : List String) : IO Json := do
  let searchPath : Lean.SearchPath := search.map System.FilePath.mk
  let mut rows := []
  for name in names do
    unless validModuleName name do throw (IO.userError "invalid compiled module name")
    let mod := (name.splitOn ".").foldl Name.str Name.anonymous
    let some path ← Lean.SearchPath.findWithExt searchPath "olean" mod
      | throw (IO.userError s!"unresolved compiled module: {name}")
    requireType path .file
    unless (← IO.FS.realPath path) == path do
      throw (IO.userError s!"redirected compiled module: {name}")
    let (data, _) ← readModuleData path
    let imports := data.imports.map (fun i => i.module.toString)
    rows := (name, Json.mkObj [("path", toJson path.toString),
      ("imports", toJson imports)]) :: rows
  return Json.mkObj rows

/-! Content identity folding. The restricted canonical JSON domain below
matches the host's sorted compact JSON for ASCII strings and containers.
Reject everything outside that domain rather than silently changing keys. -/

private def digestIdentity (path : System.FilePath) (value : Json)
    (newline : Bool := false) : IO String := do
  let encoded ← checked (canonicalIdentity value)
  IO.FS.writeFile path (encoded ++ if newline then "\n" else "")
  fileDigest path

/-- Given verified external import facts, compute exactly the portable
closure key of each node. Every non-core import must be a graph node and
the graph must be acyclic; core imports use the pinned context. -/
def closureIdentities (j : Json) : IO Json := do
  let context ← field j "context"
  let graphObj ← checked ((j.getObjVal? "graph").bind Json.getObj?)
  let objectMap ← checked (j.getObjVal? "objects")
  let core ← checked (readList j "core")
  let roots ← checked (readList j "roots")
  let graph ← checked (graphObj.toList.mapM fun (n, v) => do
    let imports ← v.getArr?
    return (n, ← imports.toList.mapM Json.getStr?))
  let names := graph.map Prod.fst
  unless core.all validModuleName && names.all validModuleName &&
      core.all (fun n => decide (n ∉ names)) do
    throw (IO.userError "invalid external closure namespace")
  let dag := graph.map fun (n, imports) => (n, imports.filter (fun d => !core.contains d))
  let order ← checked (topological dag)
  let imports := Std.HashMap.ofList graph
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "identity.json"
    let mut keys : Std.HashMap String String := {}
    for (name, _) in order do
      let obj ← checked (objectMap.getObjVal? name)
      let mut deps := []
      for dep in imports.getD name [] do
        let key ← match keys[dep]? with
          | some k => pure k
          | none =>
            if core.contains dep then pure ("core:" ++ dep)
            else throw (IO.userError "unqualified external dependency")
        deps := deps ++ [toJson [dep, key]]
      let key ← digestIdentity path (Json.arr #[toJson context, toJson name, obj, toJson deps])
      keys := keys.insert name key
    let mut result := []
    for root in roots do
      let some key := keys[root]? | throw (IO.userError "external root outside checked closure")
      result := (root, toJson key) :: result
    return Json.mkObj result

/-! Manifest assembly and preparation receipt codec. The host still observes
its own runtime context and supplies project-specific scope when needed. -/

private def stringArray (value : Json) : Except String (List String) := do
  let a ← value.getArr?
  a.toList.mapM Json.getStr?

private def selectHashes (records : Json) (paths : List String) : Except String Json := do
  let pairs ← paths.mapM fun name => do
    let value ← records.getObjVal? name
    return (name, value)
  return Json.mkObj pairs

def assembleManifest (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let tracked ← checked (readList j "tracked")
  let inventory ← checked (readList j "inventory")
  let runtime ← checked (j.getObjVal? "environment")
  let (sources, tools, replay) ← match j.getObjVal? "scope" with
    | .ok scope => do
      let sources ← checked (readList scope "source")
      let tools ← checked (readList scope "tools")
      let replay ← checked (readList scope "replay")
      pure (sources, tools, replay)
    | .error _ => do
      let required := ["lean-toolchain", "lake-manifest.json", "lean-verification.json"]
      unless required.all tracked.contains &&
          ((tracked.contains "lakefile.lean") != (tracked.contains "lakefile.toml")) do
        throw (IO.userError "track toolchain, Lake configuration/lock, and verification configuration")
      let sources := inventory.filter (·.endsWith ".lean")
      let tools := tracked.filter (fun n => !sources.contains n)
      pure (sources, tools, tracked)
  let paths := (Std.HashSet.ofList (sources ++ tools ++ replay)).toList.mergeSort (· ≤ ·)
  let records ← captureHashes root paths
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "manifest-identity"
    let sourceKey ← digestIdentity path (← checked (selectHashes records sources))
    let toolKey ← digestIdentity path (Json.mkObj [
      ("files", ← checked (selectHashes records tools)), ("runtime", runtime)])
    return Json.mkObj [("files", records), ("source", toJson sources),
      ("tools", toJson tools), ("replay", toJson replay),
      ("source_key", toJson sourceKey), ("tool_key", toJson toolKey)]

private def checkPreparation (data : Json) : Except String String := do
  let context ← (← data.getObjVal? "context").getStr?
  let _ ← stringArray (← data.getObjVal? "roots")
  let artifacts ← (← data.getObjVal? "artifacts").getObj?
  for (_, value) in artifacts.toList do
    let _ ← (← value.getObjVal? "stamp").getArr?
    let digest ← (← value.getObjVal? "sha256").getStr?
    unless isDigest digest do throw "invalid preparation artifact digest"
  return context

private def preparationEnvelope (data : Json) : IO Json := do
  let context ← checked (checkPreparation data)
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "preparation-identity"
    let key ← digestIdentity path (toJson ["external-preparation", context])
    let hash ← digestIdentity path data true
    let receipt : Receipt := ⟨receiptSchema, key, "preparation", "external", [("data.json", hash)]⟩
    return receiptJson receipt (some data)

def readPreparation (path : System.FilePath) : IO Json := do
  try
    requireType path .file
    let raw ← IO.FS.readFile path
    let record ← checked (Json.parse raw)
    let encoded ← checked (canonicalIdentity record)
    unless raw == encoded ++ "\n" do return Json.null
    let evidence ← checked (record.getObjVal? "evidence")
    let data ← checked (evidence.getObjVal? "data")
    let expected ← preparationEnvelope data
    let actualReceipt ← checked (readReceipt record true)
    let expectedReceipt ← checked (readReceipt expected true)
    unless validReceipt actualReceipt expectedReceipt.key "preparation" "external"
        ["data.json"] ["data.json"] &&
        actualReceipt.files == expectedReceipt.files do return Json.null
    return data
  catch _ => return Json.null

/-- Stage beside the existing receipt and synchronize its bytes before rename.
This preserves the existing atomic file replacement policy. -/
def writePreparation (path : System.FilePath) (data : Json) : IO Unit := do
  let record ← preparationEnvelope data
  let encoded ← checked (canonicalIdentity record)
  let some parent := path.parent | throw (IO.userError "receipt requires parent directory")
  IO.FS.createDirAll parent
  let temp ← runUtility "mktemp" #["--", (parent / ".stage-XXXXXXXX").toString]
  let stage : System.FilePath := ⟨String.ofList (temp.toList.reverse.dropWhile (· == '\n') |>.reverse)⟩
  try
    IO.FS.writeFile stage (encoded ++ "\n")
    let _ ← runUtility "sync" #["-d", "--", stage.toString]
    IO.FS.rename stage path
  finally
    removeEntry stage

/-! Common auxiliary execution and final publication. The host supplies
the observed transaction, and must establish its project-specific checks
and re-observe inputs before invoking the publication gate. -/

def runObligationCommand (j : Json) : IO Json := do
  let command ← field j "command"
  let args ← checked (readList j "args")
  let cwd : System.FilePath := ⟨← field j "cwd"⟩
  let result ← IO.Process.output { cmd := command, args := args.toArray, cwd := some cwd }
  let output := result.stdout ++ result.stderr
  unless result.exitCode == 0 do
    throw (IO.userError s!"auxiliary command failed: {command}\n{output}")
  return toJson output

private def readPayloads (j : Json) : IO (List (String × System.FilePath)) := do
  let obj ← checked ((j.getObjVal? "payloads").bind Json.getObj?)
  checked (obj.toList.mapM fun (n, v) => do
    return (n, (⟨← v.getStr?⟩ : System.FilePath)))

/-- The final gate checks coverage and fresh/reused policy before writing
any receipt. Each publication is staged independently: a filesystem failure
may leave a subset of already qualified receipts, but never a success report. -/
def finalizeEvidence (j : Json) : IO Json := do
  let steps ← checked (readSteps j)
  let required ← checked (readList j "required")
  let reused ← checked (readList j "receipts")
  let fresh ← checked ((j.getObjVal? "fresh").bind Json.getBool?)
  unless steps.map Prod.fst == required && distinctKeys steps && checkOrder [] steps &&
      reused.all (fun k => required.contains k) &&
      (Std.HashSet.ofList reused).size == reused.length &&
      (!fresh || reused.isEmpty) do
    throw (IO.userError "invalid final qualification trace")
  let bank : System.FilePath := ⟨← field j "bank"⟩
  let rows ← checked ((j.getObjVal? "publications").bind Json.getArr?)
  let retained ← checked (readList j "retained")
  let bankKeys ← checked (readList j "bank_keys")
  let mut publications := []
  let mut seen : Std.HashSet String := {}
  for row in rows do
    let req ← readEvidenceRequest row
    let payloads ← readPayloads row
    unless req.bank == bank && required.contains req.key && !seen.contains req.key &&
        (req.kind == "module" || req.kind == "obligation") do
      throw (IO.userError "publication outside qualified transaction")
    let names := payloads.map Prod.fst
    unless names.all safeFilename && (Std.HashSet.ofList names).size == names.length &&
        req.required.all names.contains && names.all req.allowed.contains do
      throw (IO.userError "invalid final payload inventory")
    for (_, source) in payloads do requireType source .file
    seen := seen.insert req.key
    publications := (req, payloads) :: publications
  for key in retained do
    unless isDigest key && reused.contains key && !seen.contains key do
      throw (IO.userError "retention outside reused transaction")
    requireType (bank / key) .dir
    seen := seen.insert key
  unless (Std.HashSet.ofList bankKeys).size == bankKeys.length &&
      seen.size == bankKeys.length && bankKeys.all seen.contains do
    throw (IO.userError "incomplete evidence publication coverage")
  let preparation ← checked (j.getObjVal? "preparation")
  let preparationPath : System.FilePath := ⟨← field preparation "path"⟩
  let preparationData ← checked (preparation.getObjVal? "data")
  -- Check the codec before touching the bank.
  let _ ← preparationEnvelope preparationData
  for (req, payloads) in publications.reverse do
    let _ ← publishEvidence req payloads
  for key in retained do
    let _ ← runUtility "touch" #["--", (bank / key).toString]
  writePreparation preparationPath preparationData
  return Json.mkObj [("required", toJson required.length),
    ("fresh", toJson (plan required reused).length), ("reused", toJson reused.length)]

/-! Live verification policy is independent of worktree preparation. A
qualified status requires current source identity and current evidence. -/

def liveStatus (same evidence : Bool) (phase : String) : String :=
  if !same || (phase == "qualified" && !evidence) then "pending" else phase

theorem liveStatus_qualified (same evidence : Bool) (phase : String)
    (h : liveStatus same evidence phase = "qualified") :
    same = true ∧ evidence = true := by
  unfold liveStatus at h
  split at h <;> simp_all

def liveSkip (same retry evidence : Bool) (phase : String) : Bool :=
  same && !retry && (phase == "failed" || evidence)

def livePoll (changed : Bool) (elapsedMs probeMs : Nat) : Bool :=
  changed || elapsedMs ≥ probeMs

private def boolField (j : Json) (name : String) : IO Bool :=
  checked ((j.getObjVal? name).bind Json.getBool?)

private def natField (j : Json) (name : String) : IO Nat :=
  checked ((j.getObjVal? name).bind Json.getNat?)

def liveDecision (j : Json) : IO Json := do
  let action ← field j "action"
  match action with
  | "status" =>
    return toJson (liveStatus (← boolField j "same") (← boolField j "evidence") (← field j "phase"))
  | "skip" =>
    return toJson (liveSkip (← boolField j "same") (← boolField j "retry")
      (← boolField j "evidence") (← field j "phase"))
  | "poll" =>
    return toJson (livePoll (← boolField j "changed") (← natField j "elapsed_ms")
      (← natField j "probe_ms"))
  | _ => throw (IO.userError "unknown live decision")

/-- Live status is an observation, not a qualification receipt. Its JSON
may contain measured fractional timings and is never used as a digest
encoding. Publish a complete state atomically in the private workspace. -/
def writeLiveState (path : System.FilePath) (data : Json) : IO Unit := do
  unless (← natField data "schema") == 1 do
    throw (IO.userError "unsupported live state schema")
  let phase ← field data "phase"
  unless ["idle", "checking", "qualified", "failed", "interrupted"].contains phase do
    throw (IO.userError "unsupported live state phase")
  let some parent := path.parent | throw (IO.userError "state requires parent directory")
  IO.FS.createDirAll parent
  let temp ← runUtility "mktemp" #["--", (parent / ".stage-XXXXXXXX").toString]
  let stage : System.FilePath := ⟨String.ofList (temp.toList.reverse.dropWhile (· == '\n') |>.reverse)⟩
  try
    IO.FS.writeFile stage (data.compress ++ "\n")
    let _ ← runUtility "sync" #["-d", "--", stage.toString]
    IO.FS.rename stage path
  finally
    removeEntry stage

/-! Private worktree preparation. The caller holds the exclusive live lock
and supplies stable captured bytes. All destructive Git operations are
restricted to the designated, canonical detached private worktree. -/

private def filePresent (path : System.FilePath) : IO Bool := do
  try
    let _ ← path.symlinkMetadata
    return true
  catch _ => return false

private def canonicalDirectory (path : System.FilePath) : IO Unit := do
  requireType path .dir
  unless (← IO.FS.realPath path) == path do
    throw (IO.userError s!"redirected live directory: {path}")

private def ensureDirectories (root : System.FilePath) (parts : List String) :
    IO System.FilePath := do
  canonicalDirectory root
  let mut current := root
  for part in parts do
    unless safeRelative part && !(part.contains '/') do
      throw (IO.userError "invalid live directory component")
    current := current / part
    unless ← filePresent current do IO.FS.createDir current
    canonicalDirectory current
  return current

private def liveSourcePath (name : String) : Bool :=
  safeRelative name && !(name.splitOn "/").contains ".git" &&
    !(name.startsWith ".lake/") && name != ".lake"

private def privateDirectory (root : System.FilePath) (relative : String) :
    IO System.FilePath := do
  unless safeRelative relative && relative.startsWith ".lake/" &&
      !(relative.splitOn "/").contains ".git" do
    throw (IO.userError "live directory must be private to .lake")
  ensureDirectories root (relative.splitOn "/")

private def verifyWorkspace (root workspace : System.FilePath) : IO Unit := do
  canonicalDirectory root
  canonicalDirectory workspace
  let top ← gitOutput workspace #["rev-parse", "--show-toplevel"]
  let original ← gitOutput root #["rev-parse", "--show-toplevel"]
  let common ← gitOutput root #["rev-parse", "--path-format=absolute", "--git-common-dir"]
  let privateCommon ← gitOutput workspace #["rev-parse", "--path-format=absolute", "--git-common-dir"]
  let originalGit ← gitOutput root #["rev-parse", "--absolute-git-dir"]
  let privateGit ← gitOutput workspace #["rev-parse", "--absolute-git-dir"]
  let branch ← gitOutput workspace #["rev-parse", "--abbrev-ref", "HEAD"]
  unless original == root.toString ++ "\n" && top == workspace.toString ++ "\n" &&
      root != workspace && common == privateCommon && originalGit != privateGit &&
      branch == "HEAD\n" do
    throw (IO.userError "live verification workspace identity mismatch")

private def gitMutation (root : System.FilePath) (args : Array String) : IO Unit := do
  let _ ← gitOutput root (#["-c", "core.hooksPath=/dev/null"] ++ args)

private def checkedDestination (workspace : System.FilePath) (name : String) :
    IO System.FilePath := do
  unless liveSourcePath name do throw (IO.userError "invalid live source path")
  let parts := name.splitOn "/"
  let parent ← ensureDirectories workspace (parts.take (parts.length - 1))
  let target := parent / (parts.getLastD "")
  if ← filePresent target then
    requireType target .file
    unless (← IO.FS.realPath target) == target do
      throw (IO.userError "redirected live destination")
  return target

/-- Prepare the private detached checkout from a staged captured snapshot.
Verify all staged digests before resetting it, then verify copied bytes
before committing. The original source checkout is never reset or cleaned. -/
def prepareLiveSnapshot (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let relative ← field j "directory"
  let stage : System.FilePath := ⟨← field j "stage"⟩
  let head ← field j "head"
  let snapshot ← field j "snapshot"
  unless validRevision head && isDigest snapshot do
    throw (IO.userError "invalid live snapshot identity")
  canonicalDirectory root
  canonicalDirectory stage
  let files ← checked ((j.getObjVal? "files").bind Json.getObj?)
  let mut rows := []
  for (name, record) in files.toList do
    let mode ← field record "mode"
    let hash ← field record "sha256"
    unless liveSourcePath name && ["100644", "100755"].contains mode &&
        isDigest hash do throw (IO.userError "invalid live file record")
    rows := (name, mode, hash) :: rows
  let hashes ← captureHashes stage (rows.map fun (n, _, _) => n)
  for (name, _, hash) in rows do
    unless (← field hashes name) == hash do
      throw (IO.userError "captured snapshot bytes changed")
  let directory ← privateDirectory root relative
  let workspace := directory / "worktree"
  unless ← filePresent workspace do
    gitMutation root #["worktree", "add", "--detach", workspace.toString, head]
  verifyWorkspace root workspace
  gitMutation workspace #["reset", "--hard", head]
  gitMutation workspace #["clean", "-fd"]
  let tracked := nulFields (← gitOutput workspace #["ls-files", "-z"])
  let selected := Std.HashSet.ofList (rows.map fun (n, _, _) => n)
  for name in tracked do
    unless liveSourcePath name do throw (IO.userError "unsupported private index path")
    unless selected.contains name do
      let target ← checkedDestination workspace name
      IO.FS.removeFile target
  for (name, mode, _) in rows do
    let target ← checkedDestination workspace name
    copyPayload (stage / name) target
    let _ ← runUtility "chmod" #[if mode == "100755" then "755" else "644", "--", target.toString]
  let copied ← captureHashes workspace (rows.map fun (n, _, _) => n)
  for (name, _, hash) in rows do
    unless (← field copied name) == hash do throw (IO.userError "private snapshot copy mismatch")
  gitMutation workspace #["add", "-A"]
  let changes ← gitOutput workspace #["diff", "--cached", "--name-only", "-z"]
  unless changes.isEmpty do
    gitMutation workspace #["-c", "user.name=Lean local verifier",
      "-c", "user.email=verification@example.invalid", "-c", "commit.gpgsign=false",
      "commit", "-qm", "Local verification snapshot " ++ snapshot]
  let result ← gitOutput workspace #["rev-parse", "HEAD"]
  return toJson (String.ofList (result.toList.filter (· != '\n')))

/-- Prepare a private dependency copy per lockfile, never mutate the
original package cache. A failed copy cannot advance its lock marker. -/
def prepareLiveDependencies (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let relative ← field j "directory"
  let directory ← privateDirectory root relative
  let workspace := directory / "worktree"
  verifyWorkspace root workspace
  let manifest := workspace / "lake-manifest.json"
  let identity ← fileDigest manifest
  let lakeDir ← ensureDirectories workspace [".lake"]
  let destination := lakeDir / "packages"
  let marker := directory / "dependency-lock"
  if ← filePresent destination then
    canonicalDirectory destination
    if ← filePresent marker then
      requireType marker .file
      if (← IO.FS.readFile marker) == identity then return toJson "reused"
  let source := root / ".lake/packages"
  let lock ← checked (Json.parse (← IO.FS.readFile manifest))
  let packages ← checked ((lock.getObjVal? "packages").bind Json.getArr?)
  if ← filePresent source then
    canonicalDirectory source
    let temp ← runUtility "mktemp" #["-d", "--", (lakeDir / "packages-XXXXXXXX").toString]
    let stage : System.FilePath := ⟨String.ofList (temp.toList.reverse.dropWhile (· == '\n') |>.reverse)⟩
    try
      let copied := stage / "packages"
      let _ ← runUtility "cp" #["-a", "--", source.toString, copied.toString]
      canonicalDirectory copied
      removeEntry destination
      IO.FS.rename copied destination
    finally removeEntry stage
  else
    unless packages.isEmpty do
      throw (IO.userError "prepare the pinned Lake dependencies in the working repository first")
    unless ← filePresent destination do IO.FS.createDir destination
  if ← filePresent marker then requireType marker .file
  IO.FS.writeFile marker identity
  return toJson "prepared"

/-! Stable source capture and native watch scheduling. Git and GNU stat
supply OS observations. The qualification callback remains project policy. -/

private def liveIndex (root : System.FilePath) : IO (List String) := do
  unless (← gitOutput root #["ls-files", "--others", "--exclude-standard", "-z"]).isEmpty do
    throw (IO.userError "stage new files or remove untracked files before live verification")
  let entries := nulFields (← gitOutput root #["ls-files", "--stage", "-z"])
  let mut names := []
  for entry in entries do
    let fields := entry.splitOn "\t"
    let metaFields := (fields.headD "").splitOn " "
    let name := "\t".intercalate (fields.drop 1)
    unless metaFields.length == 3 && ["100644", "100755"].contains (metaFields.headD "") &&
        metaFields.getLastD "" == "0" && liveSourcePath name &&
        !name.contains (Char.ofNat 65533) do
      throw (IO.userError s!"unsupported live index entry: {name}")
    let path := root / name
    if ← filePresent path then
      requireType path .file
      unless (← IO.FS.realPath path) == path do
        throw (IO.userError "redirected live source")
      names := name :: names
  return names.reverse

private def liveStats (root : System.FilePath) (names : List String) : IO (List (String × String)) := do
  let mut pending := names
  let mut records := []
  while !pending.isEmpty do
    let batch := pending.take 128
    pending := pending.drop 128
    let args := (batch.map (fun (name : String) => (root / System.FilePath.mk name).toString)).toArray
    let output ← runUtility "stat" (#["--printf=%a:%d:%i:%f:%s:%y:%z\\0", "--"] ++ args)
    let rows := nulFields output
    unless rows.length == batch.length do throw (IO.userError "incomplete live stat observation")
    records := records ++ batch.zip rows
  return records

private def observeLive (root : System.FilePath) (environment : Json)
    (stage : Option System.FilePath := none) : IO Json := do
  canonicalDirectory root
  let head := String.ofList ((← gitOutput root #["rev-parse", "HEAD"]).toList.filter (· != '\n'))
  unless validRevision head do throw (IO.userError "invalid live HEAD")
  let names ← liveIndex root
  let before ← liveStats root names
  let hashes ← captureHashes root names
  if let some dest := stage then
    canonicalDirectory dest
    for name in names do
      let target ← checkedDestination dest name
      copyPayload (root / name) target
    let copied ← captureHashes dest names
    unless copied.compress == hashes.compress do
      throw (IO.userError "live bytes changed during staging")
  let after ← liveStats root names
  unless before == after && (← liveIndex root) == names &&
      (← gitOutput root #["rev-parse", "HEAD"]) == head ++ "\n" do
    throw (IO.userError "live sources changed during observation")
  let mut records := []
  for (name, stamp) in before do
    let some permissions := (stamp.splitOn ":").headD "" |>.toNat?
      | throw (IO.userError "invalid file mode")
    let mode := if (permissions / 100) % 2 == 1 then "100755" else "100644"
    records := (name, Json.mkObj [("sha256", ← checked (hashes.getObjVal? name)),
      ("mode", toJson mode)]) :: records
  let data := Json.mkObj [("head", toJson head), ("environment", environment),
    ("files", Json.mkObj records)]
  let key ← IO.FS.withTempDir fun tmp => digestIdentity (tmp / "snapshot") data
  return Json.mkObj [("key", toJson key), ("manifest", data)]

def captureLive (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let environment ← checked (j.getObjVal? "environment")
  let stage ← match j.getObjVal? "stage" with
    | .ok value => pure (some (System.FilePath.mk (← checked value.getStr?)))
    | .error _ => pure none
  let first ← observeLive root environment stage
  let second ← observeLive root environment
  unless first.compress == second.compress do
    throw (IO.userError "source changed during capture")
  return first

/-- The caller runs this loop under an OS flock. Each callback returns a
single checked snapshot result, and does not take a second writer lock. -/
def watchLive (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let environment ← checked (j.getObjVal? "environment")
  let callback ← field j "callback"
  let args ← checked (readList j "args")
  let callbackConfig ← checked (j.getObjVal? "config")
  let once ← boolField j "once"
  let mut retry ← boolField j "retry"
  let interval ← natField j "interval_ms"
  let probe ← natField j "probe_ms"
  unless interval > 0 && interval ≤ 4294967295 && probe > 0 do
    throw (IO.userError "invalid watch interval")
  let mut last := ""
  let mut lastProbe := 0
  while true do
    let observed ← try some <$> observeLive root environment catch e =>
      if once then throw e else
        IO.eprintln s!"Live verification blocked: {e}"
        pure none
    if let some observed := observed then
      let key ← field observed "key"
      let now ← IO.monoMsNow
      if once || livePoll (key != last) (now - lastProbe) probe then
        let input := Json.mkObj [("config", callbackConfig), ("retry", toJson retry),
          ("expected", toJson key), ("environment", environment)]
        let result ← IO.Process.output { cmd := callback, args := args.toArray, cwd := some root }
          (some (input.compress ++ "\n"))
        if !result.stderr.isEmpty then IO.eprintln result.stderr
        unless result.exitCode == 0 do throw (IO.userError "live qualification callback failed")
        let response ← checked (Json.parse result.stdout)
        let phase ← field response "phase"
        if key != last || phase != "qualified" then IO.eprintln s!"{phase}: {key}"
        last := key
        lastProbe ← IO.monoMsNow
        retry := false
        if once then
          let current ← observeLive root environment
          return toJson (if phase == "qualified" && (← field current "key") == key &&
            (← field response "snapshot") == key then (0 : Nat) else 1)
    IO.sleep interval.toUInt32
  return toJson (1 : Nat)

/-- Search all requested module receipts in one native call, in bank priority
order. Each hit is independently checked by the ordinary receipt validator. -/
def lookupModules (j : Json) : IO Json := do
  let banks ← checked (readList j "banks")
  let modules ← checked ((j.getObjVal? "modules").bind Json.getObj?)
  let mut hits := []
  for (name, value) in modules.toList do
    let key ← checked value.getStr?
    unless isDigest key && validModuleName name do
      throw (IO.userError "invalid module receipt request")
    let stem := (name.splitOn ".").getLastD ""
    let required := [stem ++ ".olean"]
    let allowed := [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"].map
      (fun ext => stem ++ ext)
    for bank in banks do
      let request : EvidenceRequest := ⟨⟨bank⟩, key, "module", name, required, allowed⟩
      if let some r ← lookupEvidence request then
        hits := (name, Json.mkObj [("bank", toJson bank), ("files", filesJson r.files)]) :: hits
        break
  return Json.mkObj hits

/-- Prune only historical content-addressed entries from the writable bank.
Never traverse an entry symlink or any read-only evidence bank. -/
def pruneEvidence (j : Json) : IO Json := do
  let bank : System.FilePath := ⟨← field j "bank"⟩
  let active ← checked (readList j "active")
  let limit ← natField j "history_limit"
  unless active.all isDigest do throw (IO.userError "invalid active receipt key")
  unless ← filePresent bank do return toJson (0 : Nat)
  canonicalDirectory bank
  let live := Std.HashSet.ofList active
  let mut history : List (String × IO.FS.SystemTime) := []
  let mut removed := 0
  for entry in ← bank.readDir do
    if isDigest entry.fileName && !live.contains entry.fileName then
      let info ← entry.path.symlinkMetadata
      if info.type == .symlink then
        IO.FS.removeFile entry.path
        removed := removed + 1
      else if info.type == .dir then
        history := (entry.fileName, info.modified) :: history
  let ordered := history.mergeSort fun a b =>
    match compare a.2 b.2 with
    | .gt => true
    | .lt => false
    | .eq => a.1 ≥ b.1
  for (name, _) in ordered.drop limit do
    removeEntry (bank / name)
    removed := removed + 1
  return toJson removed

/-! Initial autonomous qualification scope: standard dependency-free Lake
projects. Unsupported projects fail closed. -/

private partial def matchComponent : List Char → List Char → Bool
  | [], cs => cs.isEmpty
  | '*' :: ps, cs => matchComponent ps cs ||
      (match cs with | [] => false | _ :: rest => matchComponent ('*' :: ps) rest)
  | '?' :: ps, _ :: cs => matchComponent ps cs
  | p :: ps, c :: cs => p == c && matchComponent ps cs
  | _, _ => false

private partial def matchGlob : List String → List String → Bool
  | [], cs => cs.isEmpty
  | "**" :: ps, cs => matchGlob ps cs ||
      (match cs with | [] => false | _ :: rest => matchGlob ("**" :: ps) rest)
  | p :: ps, c :: cs => matchComponent p.toList c.toList && matchGlob ps cs
  | _, _ => false

private def supportedGlob (s : String) : Bool :=
  safeRelative s && !s.contains '[' && !s.contains ']' && !s.contains '\\'

private def coreModule (name : String) : Bool :=
  ["Init", "Lean", "Std", "Lake"].contains ((name.splitOn ".").headD "")

private def safeOption (s : String) : Bool :=
  ["-DautoImplicit=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=true",
    "-DrelaxedAutoImplicit=false"].contains s ||
  (["-DmaxHeartbeats=", "-DmaxRecDepth="].any fun pre =>
    s.startsWith pre && ((String.ofList (s.toList.drop pre.length)).toNat?).isSome)

private def onlyFields (j : Json) (allowed : List String) : IO Unit := do
  let obj ← checked j.getObj?
  unless obj.toList.all (fun (n, _) => allowed.contains n) do
    throw (IO.userError "unsupported configuration field")

private def digestValue (value : Json) : IO String :=
  IO.FS.withTempDir fun tmp => digestIdentity (tmp / "identity") value

private def nativeCommand (root : System.FilePath) (cmd : String)
    (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := cmd, args := args, cwd := some root }
  unless result.exitCode == 0 do throw (IO.userError s!"{cmd} failed: {result.stderr}")
  return result.stdout

private def observeNativeRuntime (root : System.FilePath) : IO Json := do
  let executable ← IO.FS.realPath (← IO.appPath)
  let version ← nativeCommand root "lean" #["--version"]
  let prefixResult ← nativeCommand root "lean" #["--print-prefix"]
  let lake ← nativeCommand root "lake" #["--version"]
  let sysroot ← IO.FS.realPath ⟨String.ofList (prefixResult.toList.filter (· != '\n'))⟩
  let compiler ← IO.FS.realPath (sysroot / "bin/lean")
  let lakeBinary ← IO.FS.realPath (sysroot / "bin/lake")
  let vars ← runUtility "env" #["-0"]
  let relevant := (nulFields vars).filter fun entry =>
    let name := (entry.splitOn "=").headD ""
    ["LEAN_", "ELAN_", "LAKE_", "GIT_", "LC_"].any (name.startsWith ·) ||
      ["PATH", "HOME", "LANG", "TZ"].contains name
  let gitConfig ← gitOutput root #["config", "--list", "-z"]
  return Json.mkObj [("engine", toJson (← fileDigest executable)),
    ("lean", toJson version), ("lake", toJson lake),
    ("compiler", toJson (← fileDigest compiler)), ("lake_binary", toJson (← fileDigest lakeBinary)),
    ("sysroot", toJson sysroot.toString), ("environment", toJson (relevant.mergeSort (· ≤ ·))),
    ("git_config", toJson gitConfig)]

private def nativeManifest (root : System.FilePath) : IO Json := do
  let hosted := (← IO.getEnv "GITHUB_ACTIONS") == some "true"
  let inventory ← observeInventory root hosted [".git", ".lake", ".venv", "__pycache__"]
  let runtime ← observeNativeRuntime root
  let manifest ← assembleManifest (Json.mkObj [
    ("root", toJson root.toString), ("tracked", ← checked (inventory.getObjVal? "tracked")),
    ("inventory", ← checked (inventory.getObjVal? "inventory")), ("environment", runtime)])
  return Json.mkObj [("manifest", manifest), ("runtime", runtime),
    ("tracked", ← checked (inventory.getObjVal? "tracked"))]

private def capturedText (root : System.FilePath) (records : Json) (name : String) : IO String := do
  let expected ← field records name
  let path := root / name
  requireType path .file
  unless (← IO.FS.realPath path) == path do throw (IO.userError "redirected captured source")
  let bytes ← IO.FS.readBinFile path
  IO.FS.withTempDir fun tmp => do
    let target := tmp / "captured"
    IO.FS.writeBinFile target bytes
    unless (← fileDigest target) == expected do throw (IO.userError "captured source changed")
    IO.FS.readFile target

structure NativeModule where
  name : String
  relative : String
  sourceDir : String
  options : List String
  imports : List String := []

private def configureNative (root : System.FilePath) (manifest : Json) :
    IO (List NativeModule × List String) := do
  let records ← checked (manifest.getObjVal? "files")
  let sources ← checked (readList manifest "source")
  let config ← checked (Json.parse (← capturedText root records "lean-verification.json"))
  onlyFields config ["libraries", "targets"]
  let targets ← checked (readList config "targets")
  unless !targets.isEmpty && targets.all validModuleName do
    throw (IO.userError "invalid configured Lake targets")
  let libraries ← checked ((config.getObjVal? "libraries").bind Json.getArr?)
  unless !libraries.isEmpty do throw (IO.userError "empty qualification libraries")
  let mut modules : List NativeModule := []
  for library in libraries do
    onlyFields library ["source_dir", "globs", "options"]
    let dir ← match library.getObjVal? "source_dir" with
      | .ok value => checked value.getStr?
      | .error _ => pure "."
    unless dir == "." || safeRelative dir do throw (IO.userError "invalid source directory")
    canonicalDirectory (if dir == "." then root else root / dir)
    let options ← match library.getObjVal? "options" with
      | .ok value => checked (stringArray value)
      | .error _ => pure []
    unless options.all safeOption do throw (IO.userError "unsupported Lean option")
    let globs ← checked (readList library "globs")
    unless !globs.isEmpty && globs.all supportedGlob do
      throw (IO.userError "unsupported module glob")
    let directoryParts := if dir == "." then [] else dir.splitOn "/"
    let mut matched : Std.HashSet String := {}
    for pattern in globs do
      let selected := sources.filter fun path =>
        let parts := path.splitOn "/"
        parts.take directoryParts.length == directoryParts &&
          matchGlob (pattern.splitOn "/") (parts.drop directoryParts.length)
      unless !selected.isEmpty do throw (IO.userError s!"module glob matched nothing: {pattern}")
      for path in selected do matched := matched.insert path
    for path in matched.toList.mergeSort (· ≤ ·) do
      let parts := (path.splitOn "/").drop directoryParts.length
      let filename := parts.getLastD ""
      let stem := String.ofList (filename.toList.take (filename.length - 5))
      let name := ".".intercalate (parts.take (parts.length - 1) ++ [stem])
      unless validModuleName name && !coreModule name &&
          !(modules.any fun m => m.name == name || m.relative == path) do
        throw (IO.userError s!"duplicate or unsupported module: {name}")
      modules := ⟨name, path, dir, "-DwarningAsError=true" :: options, []⟩ :: modules
  unless !modules.isEmpty && sources.all (fun p =>
      p == "lakefile.lean" || modules.any (·.relative == p)) do
    throw (IO.userError "unregistered Lean sources")
  let mut headers := #[]
  for m in modules do
    headers := headers.push (Json.mkObj [("name", toJson m.name),
      ("source", toJson (← capturedText root records m.relative))])
  let parsed ← parseHeaders headers
  let mut result := []
  for m in modules do
    let imports ← checked (readList parsed m.name)
    unless imports.all (fun name => coreModule name || modules.any (·.name == name)) do
      throw (IO.userError s!"unregistered import in {m.name}")
    result := {m with imports := imports} :: result
  return (result, targets)

private def moduleEvidenceRequest (bank : System.FilePath) (name key : String) : EvidenceRequest :=
  let stem := (name.splitOn ".").getLastD ""
  ⟨bank, key, "module", name, [stem ++ ".olean"],
    [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"].map (stem ++ ·)⟩

private def evidencePayloads (req : EvidenceRequest) (directory : System.FilePath) :
    IO (List (String × System.FilePath)) := do
  let mut payloads := []
  for name in req.allowed do
    let path := directory / name
    if ← filePresent path then
      requireType path .file
      payloads := (name, path) :: payloads
  unless req.required.all (fun n => (payloads.map Prod.fst).contains n) do
    throw (IO.userError "missing qualified artifact")
  return payloads

private def publicationRow (req : EvidenceRequest) (payloads : List (String × System.FilePath)) : Json :=
  Json.mkObj [("bank", toJson req.bank.toString), ("key", toJson req.key),
    ("kind", toJson req.kind), ("name", toJson req.name), ("required", toJson req.required),
    ("allowed", toJson req.allowed),
    ("payloads", Json.mkObj (payloads.map fun (n, p) => (n, toJson p.toString)))]

private def nativeAuditSource (names : List String) : String :=
  String.join (names.map fun n => "import " ++ n ++ "\n") ++
  (include_str "Inspect.lean") ++
  "\nset_option maxHeartbeats 0 in\nset_option pp.fullNames true in\nrun_cmd GIRInspect.auditAxioms #[" ++
  ", ".intercalate (names.map (fun n => String.singleton (Char.ofNat 96) ++ n)) ++ "]\n"

private def nativeAuditValid (output : String) : Bool :=
  !badOutput output && (output.splitOn "depends on axioms:").length > 1

/-- Autonomous transaction for the initial dependency-free project class.
No host callback can waive the source, replay, audit or publication checks. -/
def qualifyNative (j : Json) : IO Json := do
  let started ← IO.monoMsNow
  let root : System.FilePath := ⟨← field j "root"⟩
  canonicalDirectory root
  let mode ← field j "mode"
  unless ["full", "incremental"].contains mode do throw (IO.userError "invalid qualification mode")
  let fresh := mode == "full"
  let workers ← match j.getObjVal? "workers" with
    | .ok value => checked value.getNat?
    | .error _ => pure 2
  unless workers > 0 do throw (IO.userError "worker count must be positive")
  let before ← nativeManifest root
  let manifest ← checked (before.getObjVal? "manifest")
  let runtime ← checked (before.getObjVal? "runtime")
  let records ← checked (manifest.getObjVal? "files")
  let tracked ← checked (readList before "tracked")
  let lock ← checked (Json.parse (← capturedText root records "lake-manifest.json"))
  let packages ← checked ((lock.getObjVal? "packages").bind Json.getArr?)
  unless packages.isEmpty do
    throw (IO.userError "autonomous qualification currently requires no external packages")
  let (modules, targets) ← configureNative root manifest
  unless modules.all (fun m => tracked.contains m.relative) do
    throw (IO.userError "untracked qualification module")
  let names := (modules.map (·.name)).mergeSort (· ≤ ·)
  let localGraph := modules.map fun m => (m.name, m.imports.filter names.contains)
  let order ← checked (topological localGraph)
  let orderNames := order.map Prod.fst
  let graph := Json.mkObj (localGraph.map fun (n, ds) => (n, toJson ds))
  let paths := modules.map (·.relative)
  let obj ← checked records.getObj?
  let common := Json.mkObj (obj.toList.filter fun (n, _) => !paths.contains n)
  let context ← digestValue (Json.mkObj [("kind", toJson "autonomous-lean-replay"),
    ("runtime", runtime), ("common", common)])
  let mut objects := []
  for m in modules do
    objects := (m.name, Json.mkObj [("path", toJson m.relative),
      ("source", ← checked (records.getObjVal? m.relative)), ("root", toJson m.sourceDir),
      ("options", toJson m.options), ("imports", toJson m.imports)]) :: objects
  let keys ← closureIdentities (Json.mkObj [("context", toJson context), ("graph", graph),
    ("objects", Json.mkObj objects), ("core", toJson ([] : List String)), ("roots", toJson names)])
  let directory ← privateDirectory root ".lake/lean-verification/native"
  let bank ← ensureDirectories directory ["evidence"]
  let hits ← if fresh then pure (Json.mkObj []) else lookupModules (Json.mkObj [
    ("banks", toJson [bank.toString]), ("modules", keys)])
  let sysroot : System.FilePath := ⟨← field runtime "sysroot"⟩
  let coreLib := sysroot / "lib/lean"
  canonicalDirectory coreLib
  let policyKey ← digestValue (toJson ["source-policy", ← field manifest "source_key", ← field manifest "tool_key"])
  let mut premises : List Step := [(policyKey, [])]
  if fresh then
    let args := #["--rehash", "build"] ++ targets.toArray
    let build ← IO.Process.output { cmd := "lake", cwd := some root, args := args }
    unless build.exitCode == 0 && !badOutput (build.stdout ++ build.stderr) do
      throw (IO.userError s!"standalone Lake acceptance failed:\n{build.stdout}\n{build.stderr}")
    let key ← digestValue (toJson ["package-acceptance", policyKey])
    premises := premises ++ [(key, [policyKey])]
  IO.FS.withTempDir fun out => do
    let env : Array (String × Option String) := #[
      ("LEAN_PATH", some (out.toString ++ ":" ++ coreLib.toString)), ("LEAN_SRC_PATH", none)]
    let mut jobs : List ReplayJob := []
    let mut trace := premises
    let mut reused : List String := []
    for (name, deps) in order do
      let some m := modules.find? (·.name == name) | throw (IO.userError "missing module")
      let key ← field keys name
      let target := out / ("/".intercalate (name.splitOn ".") ++ ".olean")
      let some parent := target.parent | throw (IO.userError "invalid object path")
      let req := moduleEvidenceRequest bank name key
      let action : IO String ← match hits.getObjVal? name with
        | .ok hit => do
          let files ← checked (hit.getObjVal? "files")
          reused := key :: reused
          pure (do
            restoreEvidence req files parent
            return "")
        | .error _ =>
          let sourceRoot := if m.sourceDir == "." then root else root / m.sourceDir
          pure (freshReplay (Json.mkObj [("source", toJson (root / m.relative).toString),
            ("source_root", toJson sourceRoot.toString), ("options", toJson m.options),
            ("target", toJson target.toString)]) env (some root))
      jobs := jobs ++ [⟨(name, deps), 1, action⟩]
      let depKeys ← deps.mapM (field keys)
      trace := trace ++ [(key, policyKey :: depKeys)]
    let _ ← runReplay jobs workers
    let mut publications := #[]
    let mut artifactRecords := []
    let mut retained := []
    for name in orderNames do
      let key ← field keys name
      let req := moduleEvidenceRequest bank name key
      let target := out / ("/".intercalate (name.splitOn ".") ++ ".olean")
      let some parent := target.parent | throw (IO.userError "invalid object directory")
      let payloads ← evidencePayloads req parent
      let hashes ← payloads.mapM fun (n, p) => do return (n, ← fileDigest p)
      artifactRecords := (name, toJson [toJson key, filesJson hashes]) :: artifactRecords
      if reused.contains key then retained := key :: retained
      else publications := publications.push (publicationRow req payloads)
    let moduleReused := reused.length
    let auditKey ← digestValue (Json.mkObj [("kind", toJson "autonomous-axiom-audit"),
      ("context", toJson context), ("objects", Json.mkObj artifactRecords)])
    let auditReq : EvidenceRequest := ⟨bank, auditKey, "obligation", "transitive-axioms",
      ["output.txt"], ["output.txt"]⟩
    let auditHit ← if fresh then pure none else lookupEvidence auditReq
    let auditMode ← match auditHit with
      | some r => do
        let auditDirectory := out / ".audit-restored"
        restoreEvidence auditReq (filesJson r.files) auditDirectory
        unless nativeAuditValid (← IO.FS.readFile (auditDirectory / "output.txt")) do
          throw (IO.userError "invalid retained axiom audit")
        reused := auditKey :: reused
        retained := auditKey :: retained
        pure "reused"
      | none => do
        let source := out / "AuditAxioms.lean"
        IO.FS.writeFile source (nativeAuditSource orderNames)
        let audit ← IO.Process.output {
          cmd := "lean"
          cwd := some root
          env := env
          args := #[source.toString] }
        let output := audit.stdout ++ audit.stderr
        unless audit.exitCode == 0 && nativeAuditValid output do
          throw (IO.userError s!"native transitive axiom audit failed:\n{output}")
        let payload := out / "axioms.txt"
        IO.FS.writeFile payload output
        publications := publications.push (publicationRow auditReq [("output.txt", payload)])
        pure "fresh"
    let moduleKeys ← orderNames.mapM (field keys)
    trace := trace ++ [(auditKey, moduleKeys)]
    let required := trace.map Prod.fst
    let bankKeys := moduleKeys ++ [auditKey]
    let after ← nativeManifest root
    unless before.compress == after.compress do throw (IO.userError "verification inputs changed")
    let prep := Json.mkObj [("path", toJson (directory / "preparation.json").toString),
      ("data", Json.mkObj [("context", toJson context), ("roots", toJson ([] : List String)),
        ("artifacts", Json.mkObj []), ("headers", Json.mkObj [])])]
    let coverage ← finalizeEvidence (Json.mkObj [
      ("trace", toJson (trace.map fun (k, ds) => Json.mkObj [("key", toJson k), ("deps", toJson ds)])),
      ("required", toJson required), ("receipts", toJson reused), ("fresh", toJson fresh),
      ("bank", toJson bank.toString), ("bank_keys", toJson bankKeys),
      ("publications", toJson publications), ("retained", toJson retained), ("preparation", prep)])
    let _ ← pruneEvidence (Json.mkObj [("bank", toJson bank.toString), ("active", toJson bankKeys),
      ("history_limit", toJson (1024 : Nat))])
    let elapsed := (← IO.monoMsNow) - started
    return Json.mkObj [("schema", toJson (1 : Nat)), ("scope", toJson "autonomous dependency-free Lean project"),
      ("source_key", ← checked (manifest.getObjVal? "source_key")),
      ("tool_key", ← checked (manifest.getObjVal? "tool_key")),
      ("verification", Json.mkObj [("policy", toJson mode), ("fresh_modules", toJson (names.length - moduleReused)),
        ("reused_modules", toJson moduleReused), ("coverage", coverage),
        ("obligations", Json.mkObj [("source-policy", toJson "fresh"), ("transitive-axioms", toJson auditMode)]),
        ("module_identity", toJson (← digestValue keys)), ("elapsed_ms", toJson elapsed)])]

def dispatchIO (j : Json) : IO Json := do
  let op := (j.getObjVal? "operation").bind Json.getStr?
  match op with
  | .ok "lookup" =>
    let result ← lookupEvidence (← readEvidenceRequest j)
    return match result with
      | some r => filesJson r.files
      | none => Json.null
  | .ok "publish" =>
    let req ← readEvidenceRequest j
    let obj ← checked ((j.getObjVal? "payloads").bind Json.getObj?)
    let paths ← checked (obj.toList.mapM fun (n, v) => do
      return (n, (⟨← v.getStr?⟩ : System.FilePath)))
    return filesJson (← publishEvidence req paths).files
  | .ok "restore" =>
    restoreEvidence (← readEvidenceRequest j)
      (← checked (j.getObjVal? "files")) ⟨← field j "destination"⟩
    return toJson true
  | .ok "replay" =>
    let rows ← checked ((j.getObjVal? "jobs").bind Json.getArr?)
    let jobs ← rows.toList.mapM readReplayJob
    let workers ← checked ((j.getObjVal? "workers").bind Json.getNat?)
    return toJson (← runReplay jobs workers)
  | .ok "inventory" =>
    let root : System.FilePath := ⟨← field j "root"⟩
    let hosted ← checked ((j.getObjVal? "hosted").bind Json.getBool?)
    observeInventory root hosted (← checked (readList j "skip"))
  | .ok "hashes" =>
    captureHashes ⟨← field j "root"⟩ (← checked (readList j "paths"))
  | .ok "headers" =>
    parseHeaders (← checked ((j.getObjVal? "sources").bind Json.getArr?))
  | .ok "header-details" =>
    parseHeaders (← checked ((j.getObjVal? "sources").bind Json.getArr?)) true
  | .ok "packages" => observePackages ⟨← field j "root"⟩
  | .ok "prepare-external" =>
    prepareExternal ⟨← field j "root"⟩ (← checked (readList j "roots"))
    return toJson true
  | .ok "compiled-headers" =>
    compiledHeaders (← checked (readList j "names")) (← checked (readList j "search_paths"))
  | .ok "closure-identities" => closureIdentities j
  | .ok "manifest" => assembleManifest j
  | .ok "read-preparation" => readPreparation ⟨← field j "path"⟩
  | .ok "write-preparation" =>
    writePreparation ⟨← field j "path"⟩ (← checked (j.getObjVal? "data"))
    return toJson true
  | .ok "obligation-command" => runObligationCommand j
  | .ok "finalize" => finalizeEvidence j
  | .ok "identity" =>
    IO.FS.withTempDir fun tmp => do
      return toJson (← digestIdentity (tmp / "identity") (← checked (j.getObjVal? "value")))
  | .ok "live-decision" => liveDecision j
  | .ok "live-state" =>
    writeLiveState ⟨← field j "path"⟩ (← checked (j.getObjVal? "data"))
    return toJson true
  | .ok "live-prepare" => prepareLiveSnapshot j
  | .ok "live-dependencies" => prepareLiveDependencies j
  | .ok "live-capture" => captureLive j
  | .ok "live-watch" => watchLive j
  | .ok "lookup-modules" => lookupModules j
  | .ok "prune" => pruneEvidence j
  | .ok "qualify" => qualifyNative j
  | .ok "hash" => return toJson (← fileDigest ⟨← field j "path"⟩)
  | _ => checked (dispatch j)

def run : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let value ← dispatchIO (← checked (Json.parse line))
  IO.println value.compress

end LeanVerification

def main (args : List String) : IO Unit := do
  match args with
  | [] => LeanVerification.run
  | ["qualify", root, mode] =>
    let path ← IO.FS.realPath ⟨root⟩
    let report ← LeanVerification.qualifyNative (Lean.Json.mkObj [
      ("root", Lean.toJson path.toString), ("mode", Lean.toJson mode)])
    IO.println report.compress
  | _ => throw (IO.userError "usage: lean-verification-plan qualify ROOT (incremental|full)")
