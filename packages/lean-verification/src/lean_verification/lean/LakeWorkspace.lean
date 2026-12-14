import Lake
import Lake.Load.Workspace
import Lake.Config.InstallPath

open Lean Lake System

/- Read the elaborated Lake configuration, without requesting module builds.
   This is a diagnostic inventory, not an attestation of a compiler invocation. -/

def moduleRow (lib : LeanLib) (mod : Lake.Module) : Json :=
  Json.mkObj [
    ("name", toJson mod.name.toString),
    ("library", toJson lib.name.toString),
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
  let some ws ← (Lake.loadWorkspace config).toBaseIO
    | throw (IO.userError "Could not load Lake workspace")
  let mut libraries : Array Json := #[]
  let mut modules : Array Json := #[]
  for lib in ws.root.leanLibs do
    libraries := libraries.push (Json.mkObj [
      ("name", toJson lib.name.toString),
      ("roots", toJson (lib.roots.map Name.toString)),
      ("default_facets", toJson (lib.defaultFacets.map Name.toString))
    ])
    for mod in ← lib.getModuleArray do
      modules := modules.push (moduleRow lib mod)
  IO.FS.writeFile output (Json.compress (Json.mkObj [
    ("libraries", toJson libraries),
    ("modules", toJson modules)
  ]) ++ "\n")
