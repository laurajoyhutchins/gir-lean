import LakeWorkspace

open Lean System VerificationWorkspace

def checked {α : Type} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def headers (details := false) : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let rows ← checked ((Json.parse line).bind Json.getObj?)
  let mut result : List (String × Json) := []
  for (name, value) in rows.toList do
    let source ← checked value.getStr?
    let header ← inspectHeader source name
    result := (name, if details then header.json else toJson (header.imports.map Name.toString)) :: result
  IO.println (Json.compress (Json.mkObj result))

def main (args : List String) : IO Unit := do
  match args with
  | ["headers"] => headers
  | ["header-details"] => headers true
  | [output] | [output, "generic"] =>
    let inventory ← discover (← IO.currentDir)
    let result ← exportInventory inventory (args.length == 2)
    IO.FS.writeFile output (result.compress ++ "\n")
  | _ => throw (IO.userError "usage: WorkspaceExport.lean OUTPUT [generic] | headers")
