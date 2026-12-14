import Lake
import Lake.Load.Workspace
import Lake.Config.InstallPath
import Lean.Elab.Import

open Lean Lake System

/- Read the elaborated root Lake configuration, without materializing dependencies or building modules.
   This is a diagnostic inventory, not an attestation of a compiler invocation. -/

def moduleRow (mod : Lake.Module) (imports : Array Name) : Json :=
  Json.mkObj [
    ("name", toJson mod.name.toString),
    ("library", toJson mod.lib.name.toString),
    ("imports", toJson (imports.map Name.toString)),
    ("source", toJson mod.leanFile.toString),
    ("source_root", toJson mod.rootDir.toString),
    ("options", toJson mod.leanOptions),
    ("lean_args", toJson mod.leanArgs),
    ("weak_lean_args", toJson mod.weakLeanArgs),
    ("plugins", toJson (mod.plugins.map toString)),
    ("dynlibs", toJson (mod.dynlibs.map toString)),
    ("precompile_imports", toJson mod.shouldPrecompileImports),
    ("requires_module_system", toJson mod.requiresModuleSystem),
    ("allow_non_modules", toJson mod.allowNonModules),
    ("allow_import_all", toJson mod.allowImportAll)
  ]

def main (args : List String) : IO Unit := do
  let [output] := args
    | throw (IO.userError "usage: LakeWorkspace.lean OUTPUT")
  let root ← IO.currentDir
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean?
    | throw (IO.userError "Lean installation unavailable")
  let some lake := lake?
    | throw (IO.userError "Lake installation unavailable")
  let envResult ← (Lake.Env.compute lake lean elan?).toBaseIO
  let env ← match envResult with
    | .ok value => pure value
    | .error message => throw (IO.userError message)
  let configFile : FilePath ←
    if ← (root / "lakefile.lean").pathExists then pure "lakefile.lean"
    else pure "lakefile.toml"
  unless ← (root / "lake-manifest.json").pathExists do
    throw (IO.userError "Pinned Lake manifest required")
  let config : Lake.LoadConfig := {
    lakeEnv := env
    wsDir := root
    relConfigFile := configFile
    updateDeps := false
    updateToolchain := false
  }
  let some ws ← (Lake.loadWorkspaceRoot config).toBaseIO
    | throw (IO.userError "Could not load Lake workspace")
  let mut libraries : Array Json := #[]
  let mut modules : Array Json := #[]
  let mut pending : Array Lake.Module := #[]
  for lib in ws.root.leanLibs do
    libraries := libraries.push (Json.mkObj [
      ("name", toJson lib.name.toString),
      ("roots", toJson (lib.roots.map Name.toString)),
      ("default_facets", toJson (lib.defaultFacets.map Name.toString))
    ])
    pending := pending ++ (← lib.getModuleArray)
  -- Globs seed the build, but imports can select additional buildable modules.
  -- Use Lake's own resolver and Lean's actual header parser for that closure.
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut idx := 0
  while idx < pending.size do
    let some mod := pending[idx]? | break
    idx := idx + 1
    let key := (mod.lib.name, mod.name)
    unless seen.contains key do
      seen := seen.insert key
      let source ← IO.FS.readFile mod.leanFile
      let (header, _, messages) ← Lean.Parser.parseHeader
        (Lean.Parser.mkInputContext source mod.leanFile.toString)
      if messages.hasErrors then
        for msg in messages.toList do
          IO.eprintln (← msg.toString)
        throw (IO.userError s!"invalid Lean import header: {mod.name}")
      let imports := (Lean.Elab.HeaderSyntax.imports header (includeInit := false)).map (·.module)
      modules := modules.push (moduleRow mod imports)
      for name in imports do
        if let some dep := ws.findModule? name then
          if dep.pkg.keyName == ws.root.keyName then
            pending := pending.push dep
  IO.FS.writeFile output (Json.compress (Json.mkObj [
    ("libraries", toJson libraries),
    ("modules", toJson modules)
  ]) ++ "\n")
