import LakeWorkspace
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

-- Encoded values are used only at the canonical byte/digest boundary.
private def identityArray (values : List String) : String :=
  "[" ++ ",".intercalate values ++ "]"

private def identityObject (fields : List (String × String)) : String :=
  let sorted := fields.mergeSort (fun a b => a.1 ≤ b.1)
  "{" ++ ",".intercalate (sorted.map fun (k, v) => quoteIdentity k ++ ":" ++ v) ++ "}"

private def identityStrings (values : List String) : String :=
  identityArray (values.map quoteIdentity)

private def identityStringMap (fields : List (String × String)) : String :=
  identityObject (fields.map fun (k, v) => (k, quoteIdentity v))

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
    return identityArray parts
  | .obj xs =>
    let parts ← xs.toList.mapM fun (k, v) => do
      return (k, ← canonicalIdentity v)
    return identityObject parts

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

private def validateEvidenceRequest (req : EvidenceRequest) : IO Unit := do
  unless isDigest req.key do throw (IO.userError "invalid evidence key")
  unless (req.required ++ req.allowed).all safeFilename do
    throw (IO.userError "invalid evidence payload name")

private def readEvidenceRequest (j : Json) (keyField : String := "key") : IO EvidenceRequest := do
  let req : EvidenceRequest := ⟨⟨← field j "bank"⟩, ← field j keyField,
    ← field j "kind", ← field j "name", ← checked (readList j "required"),
    ← checked (readList j "allowed")⟩
  validateEvidenceRequest req
  return req

private def moduleEvidenceRequest (bank : System.FilePath) (name key : String) : EvidenceRequest :=
  let stem := (name.splitOn ".").getLastD ""
  ⟨bank, key, "module", name, [stem ++ ".olean"],
    [".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"].map (stem ++ ·)⟩

private def readFileHashes (j : Json) : IO (List (String × String)) := do
  let obj ← checked (j.getObj?)
  checked (obj.toList.mapM fun (n, v) => do return (n, ← v.getStr?))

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
    (payloads : List (String × System.FilePath))
    (expected : Option (List (String × String)) := none) : IO Receipt := do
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
    if let some hashes := expected then
      let sorted := fun (fs : List (String × String)) => fs.mergeSort (fun a b => a.1 ≤ b.1)
      unless sorted receipt.files == sorted hashes do
        throw (IO.userError "transferred evidence changed during publication")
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
def restoreEvidence (req : EvidenceRequest) (expected : List (String × String))
    (destination : System.FilePath) : IO Unit := do
  validateEvidenceRequest req
  let some r ← lookupEvidence req | throw (IO.userError "missing or corrupt restore evidence")
  let sorted := fun (files : List (String × String)) =>
    files.mergeSort (fun a b => a.1 ≤ b.1)
  unless sorted r.files == sorted expected do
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

private def freshReplay (source sourceRoot : System.FilePath) (options : List String)
    (target : System.FilePath) (env : Array (String × Option String) := #[])
    (cwd : Option System.FilePath := none) : IO String := do
  if let some parent := target.parent then IO.FS.createDirAll parent
  let result ← IO.Process.output {
    cmd := "lean"
    env := env
    cwd := cwd
    args := (#["--root=" ++ sourceRoot.toString] ++ options.toArray ++
      #["-o", target.toString, source.toString]) }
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
    | "fresh" => do
      let source : System.FilePath := ⟨← field j "source"⟩
      let sourceRoot : System.FilePath := ⟨← field j "source_root"⟩
      let options ← checked (readList j "options")
      let target : System.FilePath := ⟨← field j "target"⟩
      pure (freshReplay source sourceRoot options target)
    | "restore" => do
      let req ← readEvidenceRequest j "receipt_key"
      let files ← readFileHashes (← checked (j.getObjVal? "files"))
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

structure InputInventory where
  tracked : List String
  inventory : List String
  deriving BEq, ToJson

def observeInputs (root : System.FilePath) (hosted : Bool)
    (skip : List String) : IO InputInventory := do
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
  return ⟨tracked, inventory⟩

def observeInventory (root : System.FilePath) (hosted : Bool)
    (skip : List String) : IO Json :=
  return toJson (← observeInputs root hosted skip)

/-- Hash in batches to avoid a subprocess per source file. The canonical
path and ordinary-file checks precede hashing. The utility must return
exactly one digest for each supplied path, in argument order. -/
abbrev FileHashes := List (String × String)

def captureFileHashes (root : System.FilePath) (paths : List String) : IO FileHashes := do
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
      records := (name, hash) :: records
  return records.reverse

def captureHashes (root : System.FilePath) (paths : List String) : IO Json :=
  return filesJson (← captureFileHashes root paths)

/-- Parse the actual captured text using the pinned Lean grammar, not a
line-oriented approximation. Preserve every explicitly imported module. -/
def parseHeaders (rows : Array Json) (details := false) : IO Json := do
  let mut result := []
  for row in rows do
    let name ← field row "name"
    let source ← field row "source"
    let header ← VerificationWorkspace.inspectHeader source name
    result := (name, if details then header.json else toJson (header.imports.map Name.toString)) :: result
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

private def digestEncoded (path : System.FilePath) (encoded : String)
    (newline : Bool := false) : IO String := do
  IO.FS.writeFile path (encoded ++ if newline then "\n" else "")
  fileDigest path

private def digestIdentity (path : System.FilePath) (value : Json)
    (newline : Bool := false) : IO String := do
  digestEncoded path (← checked (canonicalIdentity value)) newline

/-- A node carries its canonical object bytes; these are part of the digest
domain, not a second graph or serialized verification request. -/
private structure ClosureNode where
  name : String
  imports : List String
  objectBytes : String

/-- Compute portable closure keys from one typed graph. Import order is part
of the existing digest format. Every non-core edge must resolve and the
graph must be acyclic. -/
private def closureKeys (context : String) (nodes : List ClosureNode)
    (core roots : List String) : IO (List (String × String)) := do
  let names := nodes.map (·.name)
  unless core.all validModuleName && names.all validModuleName &&
      core.all (fun n => decide (n ∉ names)) do
    throw (IO.userError "invalid external closure namespace")
  let dag := nodes.map fun n => (n.name, n.imports.filter (fun d => !core.contains d))
  let order ← checked (topological dag)
  let table := Std.HashMap.ofList (nodes.map fun n => (n.name, n))
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "identity"
    let mut keys : Std.HashMap String String := {}
    for (name, _) in order do
      let some node := table[name]? | throw (IO.userError "missing closure node")
      let mut deps := []
      for dep in node.imports do
        let key ← match keys[dep]? with
          | some k => pure k
          | none =>
            if core.contains dep then pure ("core:" ++ dep)
            else throw (IO.userError "unqualified external dependency")
        deps := identityStrings [dep, key] :: deps
      let key ← digestEncoded path (identityArray [
        quoteIdentity context, quoteIdentity name, node.objectBytes, identityArray deps.reverse])
      keys := keys.insert name key
    let mut result := []
    for root in roots do
      let some key := keys[root]? | throw (IO.userError "external root outside checked closure")
      result := (root, key) :: result
    return result.reverse

/-- The external protocol decodes once; the native qualification path calls
closureKeys directly with its already typed modules. -/
def closureIdentities (j : Json) : IO Json := do
  let context ← field j "context"
  let graph ← checked ((j.getObjVal? "graph").bind Json.getObj?)
  let objects ← checked (j.getObjVal? "objects")
  let core ← checked (readList j "core")
  let roots ← checked (readList j "roots")
  let nodes ← graph.toList.mapM fun (name, value) => do
    let imports ← checked (value.getArr? >>= fun a => a.toList.mapM Json.getStr?)
    let obj ← checked (objects.getObjVal? name)
    return (⟨name, imports, ← checked (canonicalIdentity obj)⟩ : ClosureNode)
  return filesJson (← closureKeys context nodes core roots)

/-! Manifest assembly and preparation receipt codec. The host still observes
its own runtime context and supplies project-specific scope when needed. -/

private def stringArray (value : Json) : Except String (List String) := do
  let a ← value.getArr?
  a.toList.mapM Json.getStr?

structure ManifestScope where
  source : List String
  tools : List String
  replay : List String
  deriving BEq

structure CapturedManifest where
  scope : ManifestScope
  files : FileHashes
  sourceKey : String
  toolKey : String
  deriving BEq

private def defaultManifestScope (inputs : InputInventory) : IO ManifestScope := do
  let required := ["lean-toolchain", "lake-manifest.json"]
  unless required.all inputs.tracked.contains &&
      ((inputs.tracked.contains "lakefile.lean") != (inputs.tracked.contains "lakefile.toml")) do
    throw (IO.userError "track toolchain and Lake configuration/lock")
  let sources := inputs.inventory.filter (·.endsWith ".lean")
  let sourceSet := Std.HashSet.ofList sources
  let tools := inputs.tracked.filter (fun n => !sourceSet.contains n)
  return ⟨sources, tools, inputs.tracked⟩

private def selectFileHashes (records : FileHashes) (paths : List String) : FileHashes :=
  let selected := Std.HashSet.ofList paths
  records.filter (fun row => selected.contains row.1)

/-- Capture the scope once, hashing actual ordinary files in batches.
The runtime argument is canonical bytes for the digest boundary only. -/
private def captureManifest (root : System.FilePath) (scope : ManifestScope)
    (runtimeBytes : String) : IO CapturedManifest := do
  let paths := (Std.HashSet.ofList (scope.source ++ scope.tools ++ scope.replay)).toList.mergeSort (· ≤ ·)
  let records ← captureFileHashes root paths
  IO.FS.withTempDir fun tmp => do
    let path := tmp / "manifest-identity"
    let sourceKey ← digestEncoded path (identityStringMap (selectFileHashes records scope.source))
    let toolKey ← digestEncoded path (identityObject [
      ("files", identityStringMap (selectFileHashes records scope.tools)),
      ("runtime", runtimeBytes)])
    return ⟨scope, records, sourceKey, toolKey⟩

private def CapturedManifest.exportJson (manifest : CapturedManifest) : Json :=
  Json.mkObj [("files", filesJson manifest.files), ("source", toJson manifest.scope.source),
    ("tools", toJson manifest.scope.tools), ("replay", toJson manifest.scope.replay),
    ("source_key", toJson manifest.sourceKey), ("tool_key", toJson manifest.toolKey)]

-- External callers decode their own runtime and optional scope only once.
def assembleManifest (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let inputs : InputInventory := ⟨← checked (readList j "tracked"),
    ← checked (readList j "inventory")⟩
  let runtime ← checked (j.getObjVal? "environment")
  let scope ← match j.getObjVal? "scope" with
    | .ok scope => pure (⟨← checked (readList scope "source"),
        ← checked (readList scope "tools"), ← checked (readList scope "replay")⟩ : ManifestScope)
    | .error _ => defaultManifestScope inputs
  let manifest ← captureManifest root scope (← checked (canonicalIdentity runtime))
  return manifest.exportJson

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

/-- A pending publication contains typed metadata and the actual payload paths.
It is not yet a receipt: successful publication hashes the staged bytes. -/
structure EvidencePublication where
  request : EvidenceRequest
  payloads : List (String × System.FilePath)
  origin : Option System.FilePath

/-- One qualification transaction. Required keys are derived from the ordered
trace, rather than maintained in a parallel representation. Preparation data
is a storage payload in the existing persistent receipt codec. -/
structure QualificationTransaction where
  steps : List Step
  reused : List String
  fresh : Bool
  bank : System.FilePath
  bankKeys : List String
  publications : List EvidencePublication
  retained : List String
  preparationPath : System.FilePath
  preparationData : Json

structure QualificationCoverage where
  required : Nat
  fresh : Nat
  reused : Nat
  deriving ToJson

/-- The final gate checks coverage and fresh/reused policy before writing
any receipt. Each publication is staged independently: a filesystem failure
may leave a subset of already qualified receipts, but never a success report. -/
def finalizeTransaction (tx : QualificationTransaction) : IO QualificationCoverage := do
  let required := tx.steps.map Prod.fst
  unless distinctKeys tx.steps && checkOrder [] tx.steps &&
      tx.reused.all (fun k => required.contains k) &&
      (Std.HashSet.ofList tx.reused).size == tx.reused.length &&
      (!tx.fresh || tx.reused.isEmpty) do
    throw (IO.userError "invalid final qualification trace")
  let mut seen : Std.HashSet String := {}
  let mut checkedPublications := []
  for publication in tx.publications do
    let req := publication.request
    let payloads := publication.payloads
    validateEvidenceRequest req
    unless req.bank == tx.bank && required.contains req.key && !seen.contains req.key &&
        (req.kind == "module" || req.kind == "obligation") do
      throw (IO.userError "publication outside qualified transaction")
    let names := payloads.map Prod.fst
    unless names.all safeFilename && (Std.HashSet.ofList names).size == names.length &&
        req.required.all names.contains && names.all req.allowed.contains do
      throw (IO.userError "invalid final payload inventory")
    for (_, source) in payloads do requireType source .file
    let expected ← match publication.origin with
      | none => do
        if tx.reused.contains req.key then
          throw (IO.userError "reused evidence requires a checked transfer origin")
        pure none
      | some origin => do
        unless tx.reused.contains req.key && origin != tx.bank do
          throw (IO.userError "transfer outside reused transaction")
        let some receipt ← lookupEvidence { req with bank := origin }
          | throw (IO.userError "missing or corrupt transfer evidence")
        let hashes ← payloads.mapM fun (name, source) => do
          return (name, ← fileDigest source)
        let sorted := fun (fs : List (String × String)) => fs.mergeSort (fun a b => a.1 ≤ b.1)
        unless sorted hashes == sorted receipt.files do
          throw (IO.userError "transfer payload differs from qualified evidence")
        pure (some receipt.files)
    checkedPublications := (publication, expected) :: checkedPublications
    seen := seen.insert req.key
  for key in tx.retained do
    unless isDigest key && tx.reused.contains key && !seen.contains key do
      throw (IO.userError "retention outside reused transaction")
    requireType (tx.bank / key) .dir
    seen := seen.insert key
  unless (Std.HashSet.ofList tx.bankKeys).size == tx.bankKeys.length &&
      seen.size == tx.bankKeys.length && tx.bankKeys.all seen.contains do
    throw (IO.userError "incomplete evidence publication coverage")
  -- Check the persistent codec before touching the bank.
  let _ ← preparationEnvelope tx.preparationData
  for (publication, expected) in checkedPublications.reverse do
    let _ ← publishEvidence publication.request publication.payloads expected
  for key in tx.retained do
    let _ ← runUtility "touch" #["--", (tx.bank / key).toString]
  writePreparation tx.preparationPath tx.preparationData
  return ⟨required.length, (plan required tx.reused).length, tx.reused.length⟩

/-- Compatibility at the external protocol boundary only. The native caller
uses finalizeTransaction directly and never encodes or decodes this request. -/
def finalizeEvidence (j : Json) : IO Json := do
  let steps ← checked (readSteps j)
  let required ← checked (readList j "required")
  unless steps.map Prod.fst == required do
    throw (IO.userError "invalid final qualification trace")
  let reused ← checked (readList j "receipts")
  let fresh ← checked ((j.getObjVal? "fresh").bind Json.getBool?)
  let bank : System.FilePath := ⟨← field j "bank"⟩
  let rows ← checked ((j.getObjVal? "publications").bind Json.getArr?)
  let publications ← rows.toList.mapM fun row => do
    let origin ← match row.getObjVal? "origin" with
      | .error _ => pure none
      | .ok value => pure (some (System.FilePath.mk (← checked value.getStr?)))
    return (⟨← readEvidenceRequest row, ← readPayloads row, origin⟩ : EvidencePublication)
  let retained ← checked (readList j "retained")
  let bankKeys ← checked (readList j "bank_keys")
  let preparation ← checked (j.getObjVal? "preparation")
  let preparationPath : System.FilePath := ⟨← field preparation "path"⟩
  let preparationData ← checked (preparation.getObjVal? "data")
  return toJson (← finalizeTransaction ⟨steps, reused, fresh, bank, bankKeys,
    publications, retained, preparationPath, preparationData⟩)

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

private structure LiveFile where
  name : String
  mode : String
  sha256 : String
  deriving BEq

private def LiveFile.identityBytes (row : LiveFile) : String :=
  identityStringMap [("mode", row.mode), ("sha256", row.sha256)]

private def LiveFile.exportJson (row : LiveFile) : Json :=
  Json.mkObj [("mode", toJson row.mode), ("sha256", toJson row.sha256)]

private def verifyLiveHashes (root : System.FilePath) (rows : List LiveFile)
    (message : String) : IO Unit := do
  let hashes := Std.HashMap.ofList (← captureFileHashes root (rows.map (·.name)))
  for row in rows do
    unless hashes[row.name]? == some row.sha256 do throw (IO.userError message)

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
  let mut rows : List LiveFile := []
  for (name, record) in files.toList do
    let mode ← field record "mode"
    let hash ← field record "sha256"
    unless liveSourcePath name && ["100644", "100755"].contains mode &&
        isDigest hash do throw (IO.userError "invalid live file record")
    rows := ⟨name, mode, hash⟩ :: rows
  verifyLiveHashes stage rows "captured snapshot bytes changed"
  let directory ← privateDirectory root relative
  let workspace := directory / "worktree"
  unless ← filePresent workspace do
    gitMutation root #["worktree", "add", "--detach", workspace.toString, head]
  verifyWorkspace root workspace
  gitMutation workspace #["reset", "--hard", head]
  gitMutation workspace #["clean", "-fd"]
  let tracked := nulFields (← gitOutput workspace #["ls-files", "-z"])
  let selected := Std.HashSet.ofList (rows.map (·.name))
  for name in tracked do
    unless liveSourcePath name do throw (IO.userError "unsupported private index path")
    unless selected.contains name do
      let target ← checkedDestination workspace name
      IO.FS.removeFile target
  for row in rows do
    let target ← checkedDestination workspace row.name
    copyPayload (stage / row.name) target
    let _ ← runUtility "chmod" #[if row.mode == "100755" then "755" else "644", "--", target.toString]
  verifyLiveHashes workspace rows "private snapshot copy mismatch"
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

private structure LiveSnapshot where
  key : String
  head : String
  files : List LiveFile
  deriving BEq

private def LiveSnapshot.exportJson (snapshot : LiveSnapshot) (environment : Json) : Json :=
  Json.mkObj [("key", toJson snapshot.key), ("manifest", Json.mkObj [
    ("head", toJson snapshot.head), ("environment", environment),
    ("files", Json.mkObj (snapshot.files.map fun row => (row.name, row.exportJson)))])]

private def observeLive (root : System.FilePath) (environmentBytes : String)
    (stage : Option System.FilePath := none) : IO LiveSnapshot := do
  canonicalDirectory root
  let head := String.ofList ((← gitOutput root #["rev-parse", "HEAD"]).toList.filter (· != '\n'))
  unless validRevision head do throw (IO.userError "invalid live HEAD")
  let names ← liveIndex root
  let before ← liveStats root names
  let hashes ← captureFileHashes root names
  if let some dest := stage then
    canonicalDirectory dest
    for name in names do
      let target ← checkedDestination dest name
      copyPayload (root / name) target
    let copied ← captureFileHashes dest names
    unless copied == hashes do
      throw (IO.userError "live bytes changed during staging")
  let after ← liveStats root names
  unless before == after && (← liveIndex root) == names &&
      (← gitOutput root #["rev-parse", "HEAD"]) == head ++ "\n" do
    throw (IO.userError "live sources changed during observation")
  let table := Std.HashMap.ofList hashes
  let mut records : List LiveFile := []
  for (name, stamp) in before do
    let some permissions := (stamp.splitOn ":").headD "" |>.toNat?
      | throw (IO.userError "invalid file mode")
    let mode := if (permissions / 100) % 2 == 1 then "100755" else "100644"
    let some hash := table[name]? | throw (IO.userError "missing live file hash")
    records := ⟨name, mode, hash⟩ :: records
  let bytes := identityObject [("head", quoteIdentity head), ("environment", environmentBytes),
    ("files", identityObject (records.map fun row => (row.name, row.identityBytes)))]
  let key ← IO.FS.withTempDir fun tmp => digestEncoded (tmp / "snapshot") bytes
  return ⟨key, head, records⟩

def captureLive (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let environment ← checked (j.getObjVal? "environment")
  let stage ← match j.getObjVal? "stage" with
    | .ok value => pure (some (System.FilePath.mk (← checked value.getStr?)))
    | .error _ => pure none
  let environmentBytes ← checked (canonicalIdentity environment)
  let first ← observeLive root environmentBytes stage
  let second ← observeLive root environmentBytes
  unless first == second do
    throw (IO.userError "source changed during capture")
  return first.exportJson environment

/-- The caller runs this loop under an OS flock. Each callback returns a
single checked snapshot result, and does not take a second writer lock. -/
def watchLive (j : Json) : IO Json := do
  let root : System.FilePath := ⟨← field j "root"⟩
  let environment ← checked (j.getObjVal? "environment")
  let environmentBytes ← checked (canonicalIdentity environment)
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
    let observed ← try some <$> observeLive root environmentBytes catch e =>
      if once then throw e else
        IO.eprintln s!"Live verification blocked: {e}"
        pure none
    if let some observed := observed then
      let key := observed.key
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
          let current ← observeLive root environmentBytes
          return toJson (if phase == "qualified" && current.key == key &&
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
    for bank in banks do
      let request := moduleEvidenceRequest ⟨bank⟩ name key
      if let some r ← lookupEvidence request then
        hits := (name, Json.mkObj [("bank", toJson bank), ("files", filesJson r.files)]) :: hits
        break
  return Json.mkObj hits

/-- Prune only historical content-addressed entries from the writable bank.
Never traverse an entry symlink or any read-only evidence bank. -/
def pruneBank (bank : System.FilePath) (active : List String) (limit : Nat) : IO Nat := do
  unless active.all isDigest do throw (IO.userError "invalid active receipt key")
  unless ← filePresent bank do return 0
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
  return removed

def pruneEvidence (j : Json) : IO Json := do
  return toJson (← pruneBank ⟨← field j "bank"⟩ (← checked (readList j "active"))
    (← natField j "history_limit"))

/-! Initial autonomous qualification scope: standard dependency-free Lake
projects. Unsupported projects fail closed. -/

private def coreModule (name : String) : Bool :=
  ["Init", "Lean", "Std", "Lake"].contains ((name.splitOn ".").headD "")

private def digestBytes (value : String) : IO String :=
  IO.FS.withTempDir fun tmp => digestEncoded (tmp / "identity") value

private def nativeCommand (root : System.FilePath) (cmd : String)
    (args : Array String) : IO String := do
  let result ← IO.Process.output { cmd := cmd, args := args, cwd := some root }
  unless result.exitCode == 0 do throw (IO.userError s!"{cmd} failed: {result.stderr}")
  return result.stdout

private structure NativeRuntime where
  engine : String
  leanVersion : String
  lakeVersion : String
  compiler : String
  lakeBinary : String
  sysroot : String
  environment : List String
  gitConfig : String
  deriving BEq

private def NativeRuntime.identityBytes (runtime : NativeRuntime) : String :=
  identityObject [("engine", quoteIdentity runtime.engine),
    ("lean", quoteIdentity runtime.leanVersion), ("lake", quoteIdentity runtime.lakeVersion),
    ("compiler", quoteIdentity runtime.compiler), ("lake_binary", quoteIdentity runtime.lakeBinary),
    ("sysroot", quoteIdentity runtime.sysroot), ("environment", identityStrings runtime.environment),
    ("git_config", quoteIdentity runtime.gitConfig)]

private def observeNativeRuntime (root : System.FilePath) : IO NativeRuntime := do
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
  return ⟨← fileDigest executable, version, lake, ← fileDigest compiler,
    ← fileDigest lakeBinary, sysroot.toString, relevant.mergeSort (· ≤ ·), gitConfig⟩

private structure NativeManifest where
  captured : CapturedManifest
  runtime : NativeRuntime
  tracked : List String
  deriving BEq

private def nativeManifest (root : System.FilePath) : IO NativeManifest := do
  let hosted := (← IO.getEnv "GITHUB_ACTIONS") == some "true"
  let inputs ← observeInputs root hosted [".git", ".lake", ".venv", "__pycache__"]
  let runtime ← observeNativeRuntime root
  let manifest ← captureManifest root (← defaultManifestScope inputs) runtime.identityBytes
  return ⟨manifest, runtime, inputs.tracked⟩

private def capturedHash (records : Std.HashMap String String) (name : String) : IO String := do
  let some hash := records[name]? | throw (IO.userError s!"missing captured source: {name}")
  return hash

private def capturedText (root : System.FilePath) (records : Std.HashMap String String)
    (name : String) : IO String := do
  let expected ← capturedHash records name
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

private def configureNative (root : System.FilePath) (manifest : CapturedManifest) :
    IO (List NativeModule × List String) := do
  let records := Std.HashMap.ofList manifest.files
  let sources := manifest.scope.source
  let relative (p : System.FilePath) : IO String := do
    if p == root then return "."
    let pre := root.toString ++ "/"
    unless p.toString.startsWith pre do throw (IO.userError "Lake path outside project")
    let rel := String.ofList (p.toString.toList.drop pre.length)
    unless safeRelative rel do throw (IO.userError "unsupported Lake path")
    return rel
  let workspace ← VerificationWorkspace.discover root fun path => do
    let rel ← relative path
    unless sources.contains rel do throw (IO.userError "unregistered Lake source")
    capturedText root records rel
  let targets := workspace.workspace.root.leanLibs.toList.map fun lib => lib.name.toString
  unless !targets.isEmpty && targets.all validModuleName do
    throw (IO.userError "invalid Lake targets")
  let mut modules : List NativeModule := []
  for entry in workspace.modules do
    let mod := entry.module
    let name := mod.name.toString
    let rel ← relative mod.leanFile
    let dir ← relative mod.rootDir
    canonicalDirectory mod.rootDir
    unless validModuleName name && !coreModule name &&
        !(modules.any fun m => m.name == name || m.relative == rel) do
      throw (IO.userError s!"duplicate or unsupported module: {name}")
    if VerificationWorkspace.unsupported mod then
      throw (IO.userError s!"unsupported Lake configuration: {name}")
    let options ← VerificationWorkspace.genericOptions mod
    modules := ⟨name, rel, dir, options, entry.imports.toList.map Name.toString⟩ :: modules
  unless !modules.isEmpty && sources.all (fun p =>
      p == "lakefile.lean" || modules.any (·.relative == p)) do
    throw (IO.userError "unregistered Lean sources")
  for m in modules do
    unless m.imports.all (fun name => coreModule name || modules.any (·.name == name)) do
      throw (IO.userError s!"unregistered import in {m.name}")
  return (modules, targets)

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
  let manifest := before.captured
  let runtime := before.runtime
  let records := Std.HashMap.ofList manifest.files
  let tracked := before.tracked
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
  let paths := modules.map (·.relative)
  let common := manifest.files.filter (fun (n, _) => !paths.contains n)
  let context ← digestBytes (identityObject [("kind", quoteIdentity "autonomous-lean-replay"),
    ("runtime", runtime.identityBytes), ("common", identityStringMap common)])
  let nodes ← modules.mapM fun m => do
    let source ← capturedHash records m.relative
    let bytes := identityObject [("path", quoteIdentity m.relative),
      ("source", quoteIdentity source), ("root", quoteIdentity m.sourceDir),
      ("options", identityStrings m.options), ("imports", identityStrings m.imports)]
    return (⟨m.name, m.imports.filter names.contains, bytes⟩ : ClosureNode)
  let keyPairs ← closureKeys context nodes [] names
  let keys := Std.HashMap.ofList keyPairs
  let keyFor (name : String) : IO String := do
    let some key := keys[name]? | throw (IO.userError "missing module identity")
    return key
  let directory ← privateDirectory root ".lake/lean-verification/native"
  let bank ← ensureDirectories directory ["evidence"]
  let sysroot : System.FilePath := ⟨runtime.sysroot⟩
  let coreLib := sysroot / "lib/lean"
  canonicalDirectory coreLib
  let policyKey ← digestBytes (identityStrings ["source-policy", manifest.sourceKey, manifest.toolKey])
  let mut premises : List Step := [(policyKey, [])]
  if fresh then
    let args := #["--rehash", "build"] ++ targets.toArray
    let build ← IO.Process.output { cmd := "lake", cwd := some root, args := args }
    unless build.exitCode == 0 && !badOutput (build.stdout ++ build.stderr) do
      throw (IO.userError s!"standalone Lake acceptance failed:\n{build.stdout}\n{build.stderr}")
    let key ← digestBytes (identityStrings ["package-acceptance", policyKey])
    premises := premises ++ [(key, [policyKey])]
  IO.FS.withTempDir fun out => do
    let env : Array (String × Option String) := #[
      ("LEAN_PATH", some (out.toString ++ ":" ++ coreLib.toString)), ("LEAN_SRC_PATH", none)]
    let mut jobs : List ReplayJob := []
    let mut trace := premises
    let mut reused : List String := []
    for (name, deps) in order do
      let some m := modules.find? (·.name == name) | throw (IO.userError "missing module")
      let key ← keyFor name
      let target := out / ("/".intercalate (name.splitOn ".") ++ ".olean")
      let some parent := target.parent | throw (IO.userError "invalid object path")
      let req := moduleEvidenceRequest bank name key
      let hit ← if fresh then pure none else lookupEvidence req
      let action : IO String ← match hit with
        | some receipt => do
          reused := key :: reused
          pure (do
            restoreEvidence req receipt.files parent
            return "")
        | none =>
          let sourceRoot := if m.sourceDir == "." then root else root / m.sourceDir
          pure (freshReplay (root / m.relative) sourceRoot m.options target env (some root))
      jobs := jobs ++ [⟨(name, deps), 1, action⟩]
      let depKeys ← deps.mapM keyFor
      trace := trace ++ [(key, policyKey :: depKeys)]
    let _ ← runReplay jobs workers
    let mut publications : Array EvidencePublication := #[]
    let mut artifactRecords := []
    let mut retained := []
    for name in orderNames do
      let key ← keyFor name
      let req := moduleEvidenceRequest bank name key
      let target := out / ("/".intercalate (name.splitOn ".") ++ ".olean")
      let some parent := target.parent | throw (IO.userError "invalid object directory")
      let payloads ← evidencePayloads req parent
      let hashes ← payloads.mapM fun (n, p) => do return (n, ← fileDigest p)
      artifactRecords := (name, (key, hashes)) :: artifactRecords
      if reused.contains key then retained := key :: retained
      else publications := publications.push ⟨req, payloads, none⟩
    let moduleReused := reused.length
    let auditKey ← IO.FS.withTempDir fun tmp =>
      digestEncoded (tmp / "identity") (identityObject [
        ("kind", quoteIdentity "autonomous-axiom-audit"), ("context", quoteIdentity context),
        ("objects", identityObject (artifactRecords.map fun (name, key, hashes) =>
          (name, identityArray [quoteIdentity key, identityStringMap hashes])))])
    let auditReq : EvidenceRequest := ⟨bank, auditKey, "obligation", "transitive-axioms",
      ["output.txt"], ["output.txt"]⟩
    let auditHit ← if fresh then pure none else lookupEvidence auditReq
    let auditMode ← match auditHit with
      | some r => do
        let auditDirectory := out / ".audit-restored"
        restoreEvidence auditReq r.files auditDirectory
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
        publications := publications.push ⟨auditReq, [("output.txt", payload)], none⟩
        pure "fresh"
    let moduleKeys ← orderNames.mapM keyFor
    trace := trace ++ [(auditKey, moduleKeys)]
    let bankKeys := moduleKeys ++ [auditKey]
    let after ← nativeManifest root
    unless before == after do throw (IO.userError "verification inputs changed")
    let prep := Json.mkObj [("context", toJson context), ("roots", toJson ([] : List String)),
      ("artifacts", Json.mkObj []), ("headers", Json.mkObj [])]
    let coverage ← finalizeTransaction ⟨trace, reused, fresh, bank, bankKeys,
      publications.toList, retained, directory / "preparation.json", prep⟩
    let _ ← pruneBank bank bankKeys 1024
    let elapsed := (← IO.monoMsNow) - started
    return Json.mkObj [("schema", toJson (1 : Nat)), ("scope", toJson "autonomous dependency-free Lean project"),
      ("source_key", toJson manifest.sourceKey), ("tool_key", toJson manifest.toolKey),
      ("verification", Json.mkObj [("policy", toJson mode), ("fresh_modules", toJson (names.length - moduleReused)),
        ("reused_modules", toJson moduleReused), ("coverage", toJson coverage),
        ("obligations", Json.mkObj [("source-policy", toJson "fresh"), ("transitive-axioms", toJson auditMode)]),
        ("module_identity", toJson (← IO.FS.withTempDir fun tmp =>
          digestEncoded (tmp / "identity") (identityStringMap keyPairs))), ("elapsed_ms", toJson elapsed)])]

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
      (← readFileHashes (← checked (j.getObjVal? "files"))) ⟨← field j "destination"⟩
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
