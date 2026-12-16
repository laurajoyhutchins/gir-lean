import Lean

/-! The v0.16 selector-normalized metric, directly on Lean syntax. The
imported vocabulary is lexical, not semantic name resolution. -/
namespace LeanVerification.Structural
open Lean Elab

abbrev Vocabulary := Std.HashSet String

private def components (s : String) : Array String := Id.run do
  let mut parts := #[]
  let mut part := ""
  let mut quoted := false
  for ch in s.toList do
    if ch == '«' then quoted := true
    if ch == '.' && !quoted then
      parts := parts.push part
      part := ""
    else
      part := part.push ch
      if ch == '»' then quoted := false
  return parts.push part

private def join (parts : Array String) : String := String.intercalate "." parts.toList

/-- Only prefixes of dotted source identifiers can affect path cost. The
one-component prefix has the same cost whether present or absent. Gather a
superset of queries, including identifiers in plain/selector positions. -/
private partial def queries (stx : Syntax) (acc : Vocabulary) : Vocabulary :=
  match stx with
  | .ident _ _ n _ => Id.run do
    let parts := components n.toString
    let mut acc := acc
    for i in [2:parts.size+1] do
      acc := acc.insert (join (parts.extract 0 i))
    return acc
  | .node _ _ children => children.foldl (fun acc child => queries child acc) acc
  | _ => acc

/-- Intersect the original lexical suffix vocabulary with the actual path
queries. The suffix-prefix filter stops as soon as a longer suffix cannot
match any query. No name resolution or scoring rules are changed. -/
def vocabularyFor (env : Environment) (commands : Array Syntax) (importedOnly := false) : Vocabulary := Id.run do
  let wanted := commands.foldl (fun acc cmd => queries cmd acc) ({} : Vocabulary)
  if wanted.isEmpty then return {}
  let tails := wanted.fold (fun acc q => Id.run do
    let parts := components q
    let mut acc := acc
    for i in [:parts.size] do
      acc := acc.insert (join (parts.extract i parts.size))
    return acc) ({} : Vocabulary)
  -- Name.toString renders its final component either raw or escaped; a
  -- raw dot-delimited terminal segment is a necessary condition even for
  -- quoted identifiers. Fall back to lexical splitting for dotted parts.
  let terminals := wanted.fold (fun acc q => acc.insert ((q.splitOn ".").getLast!)) ({} : Vocabulary)
  return env.constants.fold (fun acc n _ => Id.run do
    if importedOnly && !env.isImportedConst n then return acc
    match n with
    | .str _ s =>
      if !s.contains '.' && !terminals.contains s && !terminals.contains ("«" ++ s ++ "»") then
        return acc
    | .num _ i => if !terminals.contains (toString i) then return acc
    | .anonymous => pure ()
    let parts := components n.toString
    let mut acc := acc
    let mut suffix := ""
    for i in [:parts.size] do
      let part := parts[parts.size - 1 - i]!
      suffix := if i == 0 then part else part ++ "." ++ suffix
      if !tails.contains suffix then break
      if wanted.contains suffix then acc := acc.insert suffix
    return acc) ({} : Vocabulary)

private def pathCost (name : String) (known : Vocabulary) : Nat := Id.run do
  let parts := components name
  for i in [:parts.size] do
    if known.contains (join (parts.extract 0 (parts.size - i))) then
      return 1 + i
  return parts.size

structure Score where
  normalized : Nat := 0
  raw : Nat := 0
  projectionDots : Nat := 0
  extraPathUnits : Nat := 0
  internalNodes : Nat := 0
  synthetic : Nat := 0
  missing : Nat := 0
  commands : Nat := 0
  deriving Inhabited, Repr, BEq

/-- The v0.16 ordering uses raw, measured frontend heartbeats as the final key. -/
def Score.rank (s : Score) (heartbeats : Nat) : Nat × Nat × Nat :=
  (s.normalized, s.raw, heartbeats)

private def leaf (s : Score) (name : String) (cost : Nat) : Score :=
  if name == "" || name == "[anonymous]" then {s with synthetic := s.synthetic + 1}
  else { s with
    normalized := s.normalized + cost
    raw := s.raw + 1
    extraPathUnits := s.extraPathUnits + (cost - 1) }

private partial def visit (known : Vocabulary) (stx : Syntax) (s : Score)
    (plain := false) (selector := false) : Except String Score := do
  match stx with
  | .missing => return {s with missing := s.missing + 1}
  | .atom _ a => return leaf s a 1
  | .ident _ _ n _ =>
    let name := n.toString
    return leaf s name (if plain then 1 else if selector then (components name).size else pathCost name known)
  | .node _ k children =>
    let s := {s with internalNodes := s.internalNodes + 1}
    if k == `Lean.Parser.Term.proj then
      unless children.size == 3 && children[1]!.isAtom && children[1]!.getAtomVal == "." do
        throw "unknown projection syntax"
      let s ← visit known children[0]! s
      visit known children[2]! {s with raw := s.raw + 1, projectionDots := s.projectionDots + 1} false true
    else
      let plain := plain || k == `Lean.Parser.Command.declId ||
        k == `Lean.Parser.Command.openSimple || k == `Lean.Parser.Command.namespace
      children.foldlM (fun acc child => visit known child acc plain selector) s

def count (known : Vocabulary) (commands : Array Syntax) : Except String Score := do
  let s ← commands.foldlM (fun acc cmd => visit known cmd acc) ({} : Score)
  return {s with commands := commands.size}

def Score.json (s : Score) : Json := Json.mkObj [
  ("tokens", toJson s.normalized), ("parser_tokens", toJson s.raw),
  ("projection_dots", toJson s.projectionDots), ("extra_path_units", toJson s.extraPathUnits),
  ("internal_nodes", toJson s.internalNodes), ("synthetic", toJson s.synthetic),
  ("missing", toJson s.missing), ("commands", toJson s.commands)]

private def parseCommands (ctx : Parser.InputContext) (env : Environment)
    (ps : Parser.ModuleParserState) (messages : MessageLog) : IO (Array Syntax) := do
  let pmctx : Parser.ParserModuleContext := {env, options := {}, currNamespace := .anonymous, openDecls := []}
  let mut ps := ps
  let mut messages := messages
  let mut commands := #[]
  repeat
    let (cmd, next, msgs) := Parser.parseCommand ctx pmctx ps messages
    ps := next
    messages := msgs
    if messages.hasErrors then
      let diagnostics ← messages.toList.mapM (fun m => m.data.toString)
      throw (IO.userError (String.intercalate "\n" diagnostics))
    if Parser.isTerminalCommand cmd then break
    commands := commands.push cmd
  return commands

private def checkedCount (known : Vocabulary) (commands : Array Syntax) : IO Score := do
  let .ok score := count known commands | throw (IO.userError "unsupported syntax in structural scoring")
  return score

/-- A session keeps only the most recently used import environment. The
key uses exactly the fixed-parser import-header equality check, including
module mode and all import modifiers. A different header requires a new
process; sessions never cross a replay epoch. -/
abbrev ImportCache := IO.Ref (Option (HeaderSyntax × Environment))

private unsafe def loadImports (ctx : Parser.InputContext) (header : HeaderSyntax)
    (messages : MessageLog) (cache : Option ImportCache) : IO Environment := do
  if messages.hasErrors then throw (IO.userError "invalid import header")
  if let some ref := cache then
    if let some (prior, env) ← ref.get then
      if prior.isModule == header.isModule && prior.imports == header.imports then
        return env
      throw (IO.userError "scorer session import header changed")
  let (env, messages) ← Elab.processHeader header {} messages ctx (mainModule := `StructuralBenchmark)
  if messages.hasErrors then throw (IO.userError "baseline import failure")
  if let some ref := cache then ref.set (some (header, env))
  return env

/-- Parse all candidates with the same baseline imports and vocabulary. Only
small score records cross the process boundary; no serialized syntax trees. -/
unsafe def compareFiles (files : List String) (cache : Option ImportCache := none) : IO Json := do
  let first :: _ := files | throw (IO.userError "provide a baseline and optional candidates")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile first
  let ctx := Parser.mkInputContext input first
  let (header, _, messages) ← Parser.parseHeader ctx
  let env ← loadImports ctx header messages cache
  let baseline : HeaderSyntax := header
  let mut parsed := #[]
  let mut allCommands := #[]
  for file in files do
    let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
    let (header, ps, messages) ← Parser.parseHeader ctx
    let candidate : HeaderSyntax := header
    unless !messages.hasErrors && candidate.isModule == baseline.isModule && candidate.imports == baseline.imports do
      throw (IO.userError s!"different or invalid import header: {file}")
    let commands ← parseCommands ctx env ps messages
    parsed := parsed.push (file, commands)
    allCommands := allCommands ++ commands
  let known := vocabularyFor env allCommands
  let mut rows := #[]
  for (file, commands) in parsed do
    let score ← checkedCount known commands
    rows := rows.push (Json.mkObj [("file", toJson file), ("score", score.json)])
  return Json.mkObj [("metric", toJson "selector-normalized-lex-v3"),
    ("normalization", toJson "selector-normalized-v2"),
    ("parseOnly", toJson true), ("rows", Json.arr rows)]

private structure PlainDecl where
  commandStart : String.Pos.Raw
  start : String.Pos.Raw
  stop : String.Pos.Raw
  parameters : Array Name
  isDefinition : Bool
  deriving Inhabited

/-- Locate a plain declaration's value without modifying its signature. -/
private def plainBody? (cmd : Syntax) : Option PlainDecl := do
  if cmd.getKind != `Lean.Parser.Command.declaration || cmd.getNumArgs != 2 then none else do
    let mods := cmd[0]
    if !mods.getArgs.all (fun a => a.getNumArgs == 0) then none else do
      let d := cmd[1]
      let k := d.getKind
      if k != `Lean.Parser.Command.definition && k != `Lean.Parser.Command.theorem then none else do
        if k == `Lean.Parser.Command.definition && (d.getNumArgs != 5 || d[4].getNumArgs != 0) then none else do
          let sig := d[2]
          let val := d[3]
          if sig.getNumArgs != 2 || sig[1].getNumArgs == 0 ||
              val.getKind != `Lean.Parser.Command.declValSimple || val.getNumArgs != 4 ||
              val[2].getArgs.any (fun a => a.getNumArgs != 0) || val[3].getNumArgs != 0 then none else do
            let mut args : Array Name := #[]
            for b in sig[0].getArgs do
              if b.getKind != `Lean.Parser.Term.explicitBinder || b.getNumArgs != 5 ||
                  b[2].getNumArgs == 0 || b[3].getNumArgs != 0 then return ← none
              for x in b[1].getArgs do
                if !x.isIdent || args.contains x.getId then return ← none
                args := args.push x.getId
            let commandStart ← cmd.getPos? true
            let start ← val[1].getPos? true
            let stop ← val[1].getTailPos? true
            return { commandStart := commandStart, start := start, stop := stop, parameters := args,
                     isDefinition := k == `Lean.Parser.Command.definition}

/-- Use the existing fixed-import parser and score fold. Restrict namespace
tracking to simple namespace commands; do not guess about sections, local
syntax, variables, or command macros before the target. -/
private def locatePlain (ctx : Parser.InputContext) (env : Environment)
    (ps : Parser.ModuleParserState) (messages : MessageLog) (targets : Array Name)
    (forbidden : Option Name := none) :
    IO (Option (Array PlainDecl)) := do
  let pmctx : Parser.ParserModuleContext := {env, options := {}, currNamespace := .anonymous, openDecls := []}
  let mut ps := ps
  let mut messages := messages
  let mut scopes : Array Name := #[.anonymous]
  let mut found : Array (Option PlainDecl) := targets.map fun _ => none
  repeat
    let (cmd, next, msgs) := Parser.parseCommand ctx pmctx ps messages
    ps := next
    messages := msgs
    if messages.hasErrors then throw (IO.userError "source is not supported by fixed-import parser")
    if Parser.isTerminalCommand cmd then break
    let k := cmd.getKind
    if k == `Lean.Parser.Command.namespace && cmd.getNumArgs == 2 && cmd[1].isIdent then
      let n := cmd[1].getId
      if !n.getPrefix.isAnonymous then return none
      scopes := scopes.push (scopes.back!.append n)
    else if k == `Lean.Parser.Command.end && cmd.getNumArgs == 2 then
      if scopes.size <= 1 then return none
      let n := scopes.back!
      if cmd[1].getNumArgs > 0 && (!cmd[1][0].isIdent ||
          cmd[1][0].getId != Name.mkSimple n.getString!) then return none
      scopes := scopes.pop
    else if k == `Lean.Parser.Command.declaration && cmd.getNumArgs == 2 then
      let d := cmd[1]
      if d.getKind != `Lean.Parser.Command.definition && d.getKind != `Lean.Parser.Command.theorem then return none
      if !d[1][0].isIdent then return none
      let id := d[1][0].getId
      let full ← if id.getRoot == `_root_ then
        pure (id.replacePrefix `_root_ .anonymous)
      else if id.getPrefix.isAnonymous then pure (scopes.back!.append id)
      else return none
      if forbidden == some full then return none
      if let some i := targets.idxOf? full then
        if found[i]!.isSome then return none
        let some info := plainBody? cmd | return none
        found := found.set! i (some info)
    else return none
  if scopes.size != 1 || found.any Option.isNone then return none
  return some (found.map Option.get!)

private def scoreEdit (file source : String) (baseline : HeaderSyntax) (env : Environment)
    (original : Array Syntax) : IO (List (String × Json)) := do
  let candidateCtx := Parser.mkInputContext source file
  let (candidateHeader, candidatePs, candidateMessages) ← Parser.parseHeader candidateCtx
  let candidate : HeaderSyntax := candidateHeader
  unless !candidateMessages.hasErrors && candidate.isModule == baseline.isModule && candidate.imports == baseline.imports do
    throw (IO.userError "candidate import header changed")
  let edited ← parseCommands candidateCtx env candidatePs candidateMessages
  let known := vocabularyFor env (original ++ edited)
  let before ← checkedCount known original
  let after ← checkedCount known edited
  let improved := after.normalized < before.normalized ||
    (after.normalized == before.normalized && after.raw < before.raw)
  return [("status", toJson (if improved then "improving" else "not-improving")),
    ("before", before.json), ("after", after.json)]

/-- Score an exact alias edit in memory with the same baseline vocabulary.
No project file is modified, and no compilation or heartbeat claim is made. -/
unsafe def previewExact (file targetName representativeName : String) (cache : Option ImportCache := none) : IO Json := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let ctx := Parser.mkInputContext input file
  let (header, ps, messages) ← Parser.parseHeader ctx
  let env ← loadImports ctx header messages cache
  let target := targetName.toName
  let representative := representativeName.toName
  let base := [("target", toJson targetName), ("representative", toJson representativeName),
    ("parseOnly", toJson true), ("heartbeats", toJson "unmeasured"), ("acceptanceEvidence", toJson false)]
  if target == representative || !env.contains representative || env.contains target then
    return Json.mkObj (base ++ [("status", toJson "unsupported"), ("reason", toJson "representative must be imported and target must be local")])
  let some infos ← locatePlain ctx env ps messages #[target]
    | return Json.mkObj (base ++ [("status", toJson "unsupported"), ("reason", toJson "not a supported plain declaration in fixed source scope")])
  let info := infos[0]!
  let start := info.start
  let stop := info.stop
  let replacement := "@_root_." ++ representative.toString ++
    String.join (info.parameters.toList.map fun a => " " ++ a.toString)
  let source := String.Pos.Raw.extract input ⟨0⟩ start ++ replacement ++
    String.Pos.Raw.extract input stop input.rawEndPos
  let original ← parseCommands ctx env ps messages
  let scores ← scoreEdit file source header env original
  return Json.mkObj (base ++ scores ++ [("startByte", toJson start.byteIdx),
    ("endByte", toJson stop.byteIdx), ("replacement", toJson replacement)])

/-- Reuse the native body locator and fixed-import score for a demand proposal.
The supplied value is the complete elaborated function, not a trusted patch. -/
unsafe def previewRewrite (file targetName value : String) (cache : Option ImportCache := none) : IO Json := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let ctx := Parser.mkInputContext input file
  let (header, ps, messages) ← Parser.parseHeader ctx
  let env ← loadImports ctx header messages cache
  let target := targetName.toName
  let base := [("target", toJson targetName), ("parseOnly", toJson true),
    ("heartbeats", toJson "unmeasured"), ("acceptanceEvidence", toJson false)]
  let unsupported := fun reason : String => Json.mkObj (base ++ [("status", toJson "unsupported"), ("reason", toJson reason)])
  if env.contains target then return unsupported "target must be local"
  let .ok _ := Parser.runParserCategory env `term value
    | return unsupported "proposal must parse as a single term"
  let some infos ← locatePlain ctx env ps messages #[target]
    | return unsupported "not a supported plain declaration in fixed source scope"
  let info := infos[0]!
  if !info.isDefinition then return unsupported "target must be a definition"
  let replacement := "(" ++ value ++ ")" ++ String.join (info.parameters.toList.map fun a => " " ++ a.toString)
  let source := String.Pos.Raw.extract input ⟨0⟩ info.start ++ replacement ++
    String.Pos.Raw.extract input info.stop input.rawEndPos
  let original ← parseCommands ctx env ps messages
  let scores ← scoreEdit file source header env original
  return Json.mkObj (base ++ scores ++ [("startByte", toJson info.start.byteIdx),
    ("endByte", toJson info.stop.byteIdx), ("replacement", toJson replacement)])

private structure HelperMember where
  name : String
  parameters : Array String
  body : String
  deriving FromJson, Inhabited

private structure HelperPlan where
  helper : String
  type : String
  value : String
  members : Array HelperMember
  deriving FromJson

/-- Insert one helper before the earliest member and replace only the member
bodies. All source ranges come from the same native parser as exact reuse. -/
unsafe def previewHelper (file planFile : String) (part := false) (insertHelper := true)
    (cache : Option ImportCache := none) : IO Json := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let .ok (plan : HelperPlan) := (Json.parse (← IO.FS.readFile planFile)).bind fromJson?
    | throw (IO.userError "invalid helper source plan")
  let input ← IO.FS.readFile file
  let ctx := Parser.mkInputContext input file
  let (header, ps, messages) ← Parser.parseHeader ctx
  let env ← loadImports ctx header messages cache
  let names := plan.members.map (·.name.toName)
  let helper := plan.helper.toName
  let base := [("helper", toJson plan.helper), ("members", toJson (plan.members.map (·.name))),
    ("parseOnly", toJson true), ("heartbeats", toJson "unmeasured"), ("acceptanceEvidence", toJson false)]
  let unsupported := fun reason : String => Json.mkObj (base ++ [("status", toJson "unsupported"), ("reason", toJson reason)])
  if (!part && names.size < 2) || (!insertHelper && names.isEmpty) ||
      names.size > 8 || (names.toList.eraseDups.length != names.size) ||
      !helper.isStr || names.contains helper || env.contains helper ||
      names.any (fun n => !n.isStr || (!part && n.getPrefix != helper.getPrefix) || env.contains n) then
    return unsupported "requires distinct local members and a fresh helper"
  let some infos ← locatePlain ctx env ps messages names (some helper)
    | return unsupported "unsupported declaration syntax or helper name collision"
  for i in [:infos.size] do
    unless infos[i]!.isDefinition && infos[i]!.parameters.map Name.toString == plan.members[i]!.parameters do
      return unsupported "member binder names or declaration kind do not match"
  let ordered := (infos.zip plan.members).qsort fun a b => a.1.start.byteIdx < b.1.start.byteIdx
  let first := if ordered.isEmpty then input.rawEndPos else ordered[0]!.1.commandStart
  let declName := if part then "_root_." ++ helper.toString else (Name.mkSimple helper.getString!).toString
  let definition := if insertHelper then
      (if ordered.isEmpty then "\n\n" else "") ++ "def " ++ declName ++ " : " ++ plan.type ++ " := " ++ plan.value ++ "\n\n"
    else ""
  let mut source := String.Pos.Raw.extract input ⟨0⟩ first ++ definition
  let mut cursor := first
  for (info, member) in ordered do
    if cursor.byteIdx > info.start.byteIdx || info.start.byteIdx >= info.stop.byteIdx then
      return unsupported "overlapping or invalid body spans"
    source := source ++ String.Pos.Raw.extract input cursor info.start ++ "(" ++ member.body ++ ")"
    cursor := info.stop
  source := source ++ String.Pos.Raw.extract input cursor input.rawEndPos
  let original ← parseCommands ctx env ps messages
  let scores ← scoreEdit file source header env original
  return Json.mkObj (base ++ scores ++ [("source", toJson source)])

/-- Observe the standard compiler's already-parsed commands. This linter
does not change the environment, source, compiler options or proof evidence. -/
def observeCompilation (commands : Array Syntax) : Command.CommandElabM Unit := do
  let some dir ← IO.getEnv "LEAN_VERIFICATION_STRUCTURAL_DIR" | return
  let env ← getEnv
  let name := env.mainModule.toString
  unless !name.isEmpty && name.toList.all (fun c => c != '/' && c != '\\' && c != Char.ofNat 0) do
    throwError "invalid measurement module name"
  let .ok score := count (vocabularyFor env commands true) commands
    | throwError "unsupported syntax in structural scoring"
  let row := Json.mkObj [("module", toJson name), ("normalization", toJson "selector-normalized-v2"),
    ("score", score.json), ("imports", toJson env.header.imports), ("isModule", toJson env.header.isModule)]
  IO.FS.writeFile (System.FilePath.mk dir / (name ++ ".json")) (row.compress ++ "\n")

initialize Command.addModuleLinter { name := `LeanVerification.Structural.observeCompilation, run := observeCompilation }

end LeanVerification.Structural

/-- The same dispatch serves one-shot commands and a scoped preview session. -/
private unsafe def dispatch (args : List String)
    (cache : Option LeanVerification.Structural.ImportCache := none) : IO Lean.Json :=
  match args with
  | ["--rewrite-preview", file, target, value] => LeanVerification.Structural.previewRewrite file target value cache
  | ["--exact-preview", file, target, representative] => LeanVerification.Structural.previewExact file target representative cache
  | ["--helper-preview", file, plan] => LeanVerification.Structural.previewHelper file plan false true cache
  | ["--helper-part-preview", file, plan, "host"] => LeanVerification.Structural.previewHelper file plan true true cache
  | ["--helper-part-preview", file, plan, "member"] => LeanVerification.Structural.previewHelper file plan true false cache
  | _ => LeanVerification.Structural.compareFiles args cache

/-- Sequential JSON-lines protocol. No edits, proof evidence, or cache state
are persisted. A failed request is returned as an error, not a score. -/
private unsafe def session : IO UInt32 := do
  let cache ← IO.mkRef none
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (reply, failed) ← try
      let .ok (args : List String) := (Lean.Json.parse line).bind Lean.fromJson?
        | throw (IO.userError "invalid scorer request")
      if args.isEmpty then throw (IO.userError "empty scorer request")
      let result ← dispatch args (some cache)
      pure (Lean.Json.mkObj [("result", result)], false)
    catch err =>
      pure (Lean.Json.mkObj [("error", Lean.toJson (toString err))], true)
    output.putStrLn reply.compress
    output.flush
    if failed then return 1
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--session"] then session else do
    IO.println (← dispatch args).compress
    return 0
