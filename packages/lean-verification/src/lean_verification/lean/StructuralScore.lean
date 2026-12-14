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

def vocabulary (env : Environment) (importedOnly := false) : Vocabulary :=
  env.constants.fold (fun acc n _ => Id.run do
    if importedOnly && !env.isImportedConst n then return acc
    let parts := components n.toString
    let mut acc := acc
    for i in [:parts.size] do
      acc := acc.insert (join (parts.extract i parts.size))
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

private def parseScore (ctx : Parser.InputContext) (env : Environment)
    (ps : Parser.ModuleParserState) (messages : MessageLog) (known : Vocabulary) : IO Score := do
  let pmctx : Parser.ParserModuleContext := {env, options := {}, currNamespace := .anonymous, openDecls := []}
  let mut ps := ps
  let mut messages := messages
  let mut score : Score := {}
  repeat
    let (cmd, next, msgs) := Parser.parseCommand ctx pmctx ps messages
    ps := next
    messages := msgs
    if messages.hasErrors then
      let diagnostics ← messages.toList.mapM (fun m => m.data.toString)
      throw (IO.userError (String.intercalate "\n" diagnostics))
    if Parser.isTerminalCommand cmd then break
    let .ok nextScore := visit known cmd score | throw (IO.userError "unsupported syntax in structural scoring")
    score := {nextScore with commands := nextScore.commands + 1}
  return score

/-- Parse all candidates with the same baseline imports and vocabulary. Only
small score records cross the process boundary; no serialized syntax trees. -/
unsafe def compareFiles (files : List String) : IO Json := do
  let first :: _ := files | throw (IO.userError "provide a baseline and optional candidates")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile first
  let ctx := Parser.mkInputContext input first
  let (header, _, messages) ← Parser.parseHeader ctx
  let (env, messages) ← Elab.processHeader header {} messages ctx (mainModule := `StructuralBenchmark)
  if messages.hasErrors then throw (IO.userError "baseline import failure")
  let baseline : HeaderSyntax := header
  let known := vocabulary env
  let mut rows := #[]
  for file in files do
    let ctx := Parser.mkInputContext (← IO.FS.readFile file) file
    let (header, ps, messages) ← Parser.parseHeader ctx
    let candidate : HeaderSyntax := header
    unless !messages.hasErrors && candidate.isModule == baseline.isModule && candidate.imports == baseline.imports do
      throw (IO.userError s!"different or invalid import header: {file}")
    let score ← parseScore ctx env ps messages known
    rows := rows.push (Json.mkObj [("file", toJson file), ("score", score.json)])
  return Json.mkObj [("metric", toJson "selector-normalized-lex-v3"),
    ("normalization", toJson "selector-normalized-v2"),
    ("parseOnly", toJson true), ("rows", Json.arr rows)]

/-- Observe the standard compiler's already-parsed commands. This linter
does not change the environment, source, compiler options or proof evidence. -/
def observeCompilation (commands : Array Syntax) : Command.CommandElabM Unit := do
  let some dir ← IO.getEnv "LEAN_VERIFICATION_STRUCTURAL_DIR" | return
  let env ← getEnv
  let name := env.mainModule.toString
  unless !name.isEmpty && name.toList.all (fun c => c != '/' && c != '\\' && c != Char.ofNat 0) do
    throwError "invalid measurement module name"
  let .ok score := count (vocabulary env true) commands
    | throwError "unsupported syntax in structural scoring"
  let row := Json.mkObj [("module", toJson name), ("normalization", toJson "selector-normalized-v2"),
    ("score", score.json), ("imports", toJson env.header.imports), ("isModule", toJson env.header.isModule)]
  IO.FS.writeFile (System.FilePath.mk dir / (name ++ ".json")) (row.compress ++ "\n")

initialize Command.addModuleLinter { name := `LeanVerification.Structural.observeCompilation, run := observeCompilation }

end LeanVerification.Structural

unsafe def main (args : List String) : IO UInt32 := do
  IO.println (← LeanVerification.Structural.compareFiles args).compress
  return 0
