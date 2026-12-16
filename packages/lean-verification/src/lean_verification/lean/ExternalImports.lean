import Lean

open Lean

/-- Read the compiled import header. Lean 4.36 uses the same header for
    exported/private/server module data and executable IR data.
    Keep every import flag's dependency for conservative closure coverage. -/
def main (args : List String) : IO Unit := do
  for arg in args do
    let mod := (arg.splitOn ".").foldl Name.str Name.anonymous
    let path ← findOLean mod
    let (data, _) ← readModuleData path
    let imports := data.imports.map fun i => i.module.toString
    IO.println <| (Json.mkObj [
      ("module", toJson arg),
      ("path", toJson path.toString),
      ("imports", toJson imports)]).compress
