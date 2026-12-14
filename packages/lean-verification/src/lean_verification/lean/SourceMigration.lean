import Lean.Elab.Tactic
import Lean.Meta.Check

/-! Temporary source migration tools. These commands are not imported by the
mathematical compiler or installed as a project Lake target. -/
namespace LeanVerification.SourceMigration
open Lean Meta Elab

private def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | e => e

/-- Source-local migration qualification. Elaborate the original RHS in its
actual declaration context, synthesize independently, and check data equality.
This term is used only in temporary trial sources. -/
syntax (name := checkedReplacement) "verified_replacement% " "(" term ")" "(" term ")" : term
@[term_elab checkedReplacement] def elabCheckedReplacement : Term.TermElab := fun stx expected? => do
  let some expected := expected? | throwError "replacement type required"
  -- Elaborate the replacement first, so the old body cannot affect its search.
  let after ← Term.elabTermEnsuringType stx[2] (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let after ← instantiateMVars after
  if after.hasMVar || after.hasSorry then throwError "proposed term is incomplete"
  let before ← Term.elabTermEnsuringType stx[5] (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let before ← instantiateMVars before
  if before.hasMVar || before.hasSorry then throwError "original term is incomplete"
  unless ← isDefEq before after do throwError "proposed term differs from original"
  let eq ← mkEq before after
  let mut locals := #[]
  for d in ← getLCtx do
    locals := locals.push d.toExpr
  checkWithKernel (← mkLambdaFVars locals (← mkExpectedTypeHint (← mkEqRefl before) eq))
  return after

/-- Obtain the exact RHS range of an ordinary `def` from the current module's
elaborated declaration range and Lean's own command parser. Other declaration
forms are deliberately skipped. The caller never searches for `:=` in text. -/
private def locateBody (n : Name) : Term.TermElabM Json := do
  let ci ← getConstInfo n
  let env ← getEnv
  let fm ← getFileMap
  let some ranges ← findDeclarationRanges? ci.name | throwError "no declaration range"
  if (env.getModuleIdxFor? ci.name).isSome then throwError "expected current module declaration"
  let start := fm.ofPosition ranges.range.pos
  let stop := fm.ofPosition ranges.range.endPos
  let source := fm.source.extract (fm.source.pos! start) (fm.source.pos! stop)
  let .ok cmd := Parser.runParserCategory env `command source | throwError "cannot parse declaration range"
  unless cmd.isOfKind ``Parser.Command.declaration do throwError "not an ordinary declaration"
  let defn := cmd[1]
  unless defn.isOfKind ``Parser.Command.definition do throwError "not a def"
  let rhs := defn[3]
  unless rhs.isOfKind ``Parser.Command.declValSimple do throwError "not a simple RHS"
  unless rhs[2].getArgs.all (·.getArgs.isEmpty) && rhs[3].getArgs.isEmpty &&
      defn[4].getArgs.isEmpty do throwError "termination, where or deriving suffix unsupported"
  let body := rhs[1]
  let some range := body.getRange? | throwError "no body range"
  let head := (resultType ci.type).getAppFn
  let kind := match head with
    | .const n _ => n.toString
    | _ => ""
  return Json.mkObj [("name", toJson ci.name.toString),
    ("start", toJson (start.byteIdx + range.start.byteIdx)),
    ("stop", toJson (start.byteIdx + range.stop.byteIdx)),
    ("resultHead", toJson kind)]

elab "#locate_declaration_body " n:ident : command => do
  Elab.Command.liftTermElabM do
    let row ← try locateBody n.getId
      catch e => pure (Json.mkObj [("name", toJson n.getId.toString),
        ("error", toJson (← e.toMessageData.toString))])
    IO.println ("LEAN_DECLARATION_RANGE " ++ row.compress)

end LeanVerification.SourceMigration
