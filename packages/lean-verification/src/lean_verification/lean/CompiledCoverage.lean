import Lean

open Lean System

/- Inventory the exact compiled declaration payload that leanchecker consumes.
   This does not assert that all declarations were kernel checked. -/
unsafe def main (args : List String) : IO Unit := do
  let output :: paths := args
    | throw (IO.userError "usage: CompiledCoverage.lean OUTPUT OLEAN...")
  if paths.isEmpty then
    throw (IO.userError "empty compiled inventory")
  let mut rows : Array Json := #[]
  for path in paths do
    let file : FilePath := path
    let mut parts := #[file]
    let server := OLeanLevel.server.adjustFileName file
    let privateFile := OLeanLevel.private.adjustFileName file
    if ← server.pathExists then
      parts := parts.push server
      if ← privateFile.pathExists then
        parts := parts.push privateFile
    else if ← privateFile.pathExists then
      throw (IO.userError s!"Private artifact without server artifact: {file}")
    let data ← readModuleDataParts parts
    let some (mod, _) := data.back?
      | throw (IO.userError s!"No compiled module data: {file}")
    let mut checked : Array String := #[]
    let mut skipped : Array Json := #[]
    for n in mod.constNames, ci in mod.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped.push (Json.mkObj [
          ("name", toJson n.toString),
          ("unsafe", toJson ci.isUnsafe),
          ("partial", toJson ci.isPartial)
        ])
      else
        checked := checked.push n.toString
    rows := rows.push (Json.mkObj [
      ("file", toJson path),
      ("eligible", toJson checked),
      ("skipped", toJson skipped)
    ])
  IO.FS.writeFile output (Json.compress (toJson rows) ++ "\n")
