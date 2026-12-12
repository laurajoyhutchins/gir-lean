import Lean

/-! Appended to imports of all first-party mathematical modules by
statement_inventory.py. Inventory types, not proof bodies or dependencies.
This is a read-only inspection of the built environment. -/
open Lean Elab Command

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def statementOwner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

private def statementModule (m : Name) : Bool :=
  (`GIR).isPrefixOf m ||
    (#[`FrozenContract, `ContractInput, `FinalAcceptance, `RawCounter,
       `ContractGIRBridge] : Array Name).contains m

set_option maxHeartbeats 0 in
set_option pp.fullNames true in
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (fun acc n _ =>
    match statementOwner env n with
    | some m => if statementModule m then acc.push n else acc
    | none => acc) (#[] : Array Name)
  if names.isEmpty then
    throwError "No first-party declarations found"
  for n in names.qsort Name.lt do
    let some c := env.find? n | throwError m!"Missing declaration: {n}"
    let some m := statementOwner env n | throwError m!"Missing owner: {n}"
    let typ ← liftTermElabM do Meta.ppExpr c.type
    let row := Json.mkObj [
      ("module", toJson m.toString),
      ("name", toJson n.toString),
      ("kind", toJson (declarationKind c)),
      ("privateName", toJson (n.toString.startsWith "_private.")),
      ("type", toJson typ.pretty)]
    IO.println row.compress
