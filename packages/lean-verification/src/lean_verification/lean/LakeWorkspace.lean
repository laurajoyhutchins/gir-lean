import Lake
import Lake.Load.Workspace
import Lake.Config.InstallPath
import Lean.Elab.Import

open Lean Lake System

namespace VerificationWorkspace

structure HeaderInfo where
  imports : Array Name
  umbrella : Bool

structure ModuleEntry where
  module : Lake.Module
  header : HeaderInfo

def ModuleEntry.imports (entry : ModuleEntry) : Array Name := entry.header.imports

structure Inventory where
  workspace : Lake.Workspace
  modules : Array ModuleEntry

def inspectHeader (source name : String) : IO HeaderInfo := do
  let ctx := Lean.Parser.mkInputContext source name
  let (header, ps, messages) ← Lean.Parser.parseHeader ctx
  if messages.hasErrors then
    for msg in messages.toList do
      IO.eprintln (← msg.toString)
    throw (IO.userError s!"invalid Lean import header: {name}")
  let imports := (Lean.Elab.HeaderSyntax.imports header (includeInit := false)).map (·.module)
  let umbrella := ctx.atEnd ps.pos && !Lean.Elab.HeaderSyntax.isModule header && header.raw[1].isNone
  return ⟨imports, umbrella⟩

def explicitImports (source name : String) : IO (Array Name) := do
  return (← inspectHeader source name).imports

def HeaderInfo.json (h : HeaderInfo) : Json :=
  Json.mkObj [("imports", toJson (h.imports.map Name.toString)), ("umbrella", toJson h.umbrella)]

/-- Load only the root package, without materializing dependencies or building modules.
The caller can supply a reader enforcing captured source identity. -/
def discover (root : FilePath) (readSource : FilePath → IO String := IO.FS.readFile) : IO Inventory := do
  let result ← IO.Process.output {cmd := "lean", args := #["--print-prefix"], cwd := some root}
  unless result.exitCode == 0 do throw (IO.userError "Lean installation unavailable")
  let lean ← LeanInstall.get ⟨result.stdout.trimAscii.toString⟩
  let lake := LakeInstall.ofLean lean
  let elan? ← Lake.findElanInstall?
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
  let mut modules : Array ModuleEntry := #[]
  let mut pending : Array Lake.Module := #[]
  for lib in ws.root.leanLibs do
    pending := pending ++ (← lib.getModuleArray)
  let mut seen : Std.HashSet (Name × Name) := {}
  let mut idx := 0
  while idx < pending.size do
    let some mod := pending[idx]? | break
    idx := idx + 1
    let key := (mod.lib.name, mod.name)
    unless seen.contains key do
      seen := seen.insert key
      let header ← inspectHeader (← readSource mod.leanFile) mod.leanFile.toString
      modules := modules.push ⟨mod, header⟩
      for name in header.imports do
        if let some dep := ws.findModule? name then
          if dep.pkg.keyName == ws.root.keyName then
            pending := pending.push dep
  return ⟨ws, modules⟩

def unsupported (mod : Lake.Module) : Bool :=
  !mod.leanArgs.isEmpty || !mod.weakLeanArgs.isEmpty || !mod.plugins.isEmpty ||
  !mod.dynlibs.isEmpty || mod.shouldPrecompileImports || mod.requiresModuleSystem ||
  mod.allowNonModules || mod.allowImportAll

/-- Fixed generic verification policy; options come from Lake, never a parallel config. -/
def genericOptions (mod : Lake.Module) : IO (List String) := do
  let mut options := ["-DwarningAsError=true"]
  for (name, value) in mod.leanOptions.toOptions do
    match name, value with
    | `warningAsError, .ofBool true => pure ()
    | `autoImplicit, .ofBool _ | `relaxedAutoImplicit, .ofBool _ =>
      options := (s!"-D{name}={value}") :: options
    | `maxHeartbeats, .ofNat _ | `maxRecDepth, .ofNat _ =>
      options := (s!"-D{name}={value}") :: options
    | _, _ => throw (IO.userError s!"unsupported Lean option: {name}")
  return options.mergeSort (· ≤ ·)

/-! Optional interoperability export. Native consumers use Inventory directly. -/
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

def exportInventory (inventory : Inventory) (generic : Bool := false) : IO Json := do
  let libraries := inventory.workspace.root.leanLibs.map fun lib => Json.mkObj [
      ("name", toJson lib.name.toString),
      ("roots", toJson (lib.roots.map Name.toString)),
      ("default_facets", toJson (lib.defaultFacets.map Name.toString))]
  let modules ← inventory.modules.mapM fun entry => do
    let row := (moduleRow entry.module entry.imports).setObjVal! "umbrella" (toJson entry.header.umbrella)
    if generic then
      let options ← genericOptions entry.module
      return row.setObjVal! "verification_options" (toJson options)
    else return row
  return Json.mkObj [("libraries", toJson libraries), ("modules", toJson modules)]

end VerificationWorkspace
