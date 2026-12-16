import Lean

/-! Shared read-only inspection of the elaborated environment.
The Python driver appends a command with explicit module ownership.
Axiom qualification uses Lean's native collector. -/
open Lean Elab Command

namespace GIRInspect

private def owner (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

private def internal (modules : Array Name) (env : Environment) (n : Name) : Bool :=
  match owner env n with
  | some m => modules.contains m
  | none => false

private def catalog (modules : Array Name) (env : Environment) : Array Name := Id.run do
  let mut selected : Std.HashSet Name := {}
  for m in modules do
    selected := selected.insert m
  let moduleNames := env.header.moduleNames
  return env.constants.fold (fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if selected.contains moduleNames[idx.toNat]! then acc.push n else acc
    | none => acc) (#[] : Array Name)

private def refs (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? true then
    ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo v => ds := ds ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => ds := ds.push v.induct
  | .recInfo v =>
    ds := ds ++ v.all.toArray
    for rule in v.rules do
      ds := ds.push rule.ctor
      ds := ds ++ rule.rhs.getUsedConstants
  | _ => pure ()
  let mut seen : Std.HashSet Name := {}
  let mut unique : Array Name := #[]
  for d in ds do
    unless seen.contains d do
      seen := seen.insert d
      unique := unique.push d
  return unique.qsort Name.lt

set_option maxHeartbeats 0 in
def auditAxioms (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := catalog modules env
  if names.isEmpty then
    throwError "No project declarations found for axiom qualification"
  for name in names.qsort Name.lt do
    let axs ← Lean.collectAxioms name
    let unexpected := axs.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError m!"Unauthorized axioms in {name}: {unexpected}"
    let axNames := String.intercalate ", " (axs.toList.map toString)
    IO.println s!"Axiom audit: {name} depends on axioms: [{axNames}]"
  logInfo m!"Qualified {names.size} repository declarations against the foundational axiom allowlist"

set_option maxHeartbeats 0 in
def auditClosure (auditRoots modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for root in auditRoots do
    unless internal modules env root do
      throwError m!"Missing repository audit root: {root}"
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := {}
    let mut boundary : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some c := env.find? n
          | throwError m!"Missing declaration: {n}"
        let some m := owner env n
          | throwError m!"Missing module owner: {n}"
        IO.println s!"node\t{root}\t{m}\t{n}"
        for d in refs c do
          if internal modules env d then
            IO.println s!"edge\t{root}\t{n}\t{d}"
            unless seen.contains d do
              pending := pending.push d
          else
            boundary := boundary.insert d
            IO.println s!"external\t{root}\t{n}\t{d}"
    let axs ← Lean.collectAxioms root
    IO.println s!"summary\t{root}\t{seen.size}\t{boundary.size}\t{axs}"

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-! Normalization shared with consolidation. Exact catalog identities retain
binder annotations; candidate grouping may use Lean's coarser Expr equality. -/
private abbrev ExpressionRenaming := Std.HashMap Name Name

private partial def normalizeExpression (localNames : Std.HashSet Name)
    (abstractLocal : Bool) (e : Expr) : StateM ExpressionRenaming Expr := do
  let norm := normalizeExpression localNames abstractLocal
  match e with
  | .app f a => return .app (← norm f) (← norm a)
  | .lam _ t b bi => return .lam .anonymous (← norm t) (← norm b) bi
  | .forallE _ t b bi => return .forallE .anonymous (← norm t) (← norm b) bi
  | .letE _ t v b nd => return .letE .anonymous (← norm t) (← norm v) (← norm b) nd
  | .mdata _ b => norm b
  | .proj n i b => return .proj n i (← norm b)
  | .const n us =>
    if abstractLocal && localNames.contains n then
      let slots ← get
      match slots.get? n with
      | some replacement => return .const replacement us
      | none =>
        let replacement := Name.num (Name.str .anonymous "_consolidationSlot") slots.size
        set (slots.insert n replacement)
        return .const replacement us
    else return e
  | _ => return e

private def canonicalLevels (params : List Name) : List Level :=
  (List.range params.length).map fun i =>
    Level.param (Name.num (Name.str .anonymous "_consolidationLevel") i)

private def normalizedExpressions (c : ConstantInfo) (body : Option Expr)
    (localNames : Std.HashSet Name := {}) (shape := false) : Nat × Expr × Option Expr := Id.run do
  let params := c.levelParams
  let levels := canonicalLevels params
  let prepare (e : Expr) := e.instantiateLevelParams params levels
  let action : StateM ExpressionRenaming (Expr × Option Expr) := do
    let t ← normalizeExpression localNames shape (prepare c.type)
    let v ← match body with
      | none => pure none
      | some e => some <$> normalizeExpression localNames shape (prepare e)
    return (t, v)
  let ((t, v), _) := action.run {}
  return (params.length, t, v)

private def tagged (tag : String) (args : Array Json := #[]) : Json :=
  .arr (#[toJson tag] ++ args)

private def identityName : Name → Json
  | .anonymous => tagged "anonymous"
  | .str p s => tagged "str" #[identityName p, toJson s]
  | .num p n => tagged "num" #[identityName p, toJson n]

private def identityLevel : Level → Json
  | .zero => tagged "zero"
  | .succ u => tagged "succ" #[identityLevel u]
  | .max u v => tagged "max" #[identityLevel u, identityLevel v]
  | .imax u v => tagged "imax" #[identityLevel u, identityLevel v]
  | .param n => tagged "param" #[identityName n]
  | .mvar n => tagged "mvar" #[identityName n.name]

private def identityBinder : BinderInfo → Json
  | .default => toJson "explicit"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instance"

private structure IdentityDAG where
  memo : ExprStructMap Nat := {}
  nodes : Array Json := #[]

private partial def identityNode (e : Expr) : StateM IdentityDAG Nat := do
  if let some i := (← get).memo.get? ⟨e⟩ then return i
  let node ← match e with
    | .bvar i => pure (tagged "bvar" #[toJson i])
    | .fvar i => pure (tagged "fvar" #[identityName i.name])
    | .mvar i => pure (tagged "mvar" #[identityName i.name])
    | .sort u => pure (tagged "sort" #[identityLevel u])
    | .const n us => pure (tagged "const" #[identityName n, toJson (us.map identityLevel)])
    | .app f a => pure (tagged "app" #[toJson (← identityNode f), toJson (← identityNode a)])
    | .lam _ t b bi => pure (tagged "lam" #[identityBinder bi, toJson (← identityNode t), toJson (← identityNode b)])
    | .forallE _ t b bi => pure (tagged "forall" #[identityBinder bi, toJson (← identityNode t), toJson (← identityNode b)])
    | .letE _ t v b nd => pure (tagged "let" #[toJson nd, toJson (← identityNode t), toJson (← identityNode v), toJson (← identityNode b)])
    | .lit (.natVal n) => pure (tagged "nat" #[toJson n])
    | .lit (.strVal s) => pure (tagged "string" #[toJson s])
    | .mdata _ b => return ← identityNode b
    | .proj n i b => pure (tagged "proj" #[identityName n, toJson i, toJson (← identityNode b)])
  let s ← get
  let i := s.nodes.size
  set ({memo := s.memo.insert ⟨e⟩ i, nodes := s.nodes.push node} : IdentityDAG)
  return i

private def expressionIdentity (arity : Nat) (e : Expr) : Json :=
  let (root, state) := (identityNode e).run {}
  Json.mkObj [("universeArity", toJson arity), ("root", toJson root), ("nodes", toJson state.nodes)]

private def kernelHints : ReducibilityHints → Json
  | .opaque => tagged "opaque"
  | .abbrev => tagged "abbrev"
  | .regular h => tagged "regular" #[toJson h.toNat]

private def kernelSafety : DefinitionSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

private def kernelQuotKind : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

private def kernelMetadata (env : Environment) (c : ConstantInfo) : Json :=
  let names (ns : List Name) := toJson (ns.map identityName)
  let common := [("name", identityName c.name), ("universeArity", toJson c.levelParams.length),
    ("reducibility", toJson (getReducibilityStatusCore env c.name).toAttrString)]
  let fields := match c with
    | .axiomInfo v => [("isUnsafe", toJson v.isUnsafe)]
    | .defnInfo v => [("safety", toJson (kernelSafety v.safety)), ("hints", kernelHints v.hints),
        ("all", names v.all)]
    | .thmInfo v => [("all", names v.all)]
    | .opaqueInfo v => [("isUnsafe", toJson v.isUnsafe), ("all", names v.all)]
    | .quotInfo v => [("quotKind", toJson (kernelQuotKind v.kind))]
    | .inductInfo v => [("numParams", toJson v.numParams), ("numIndices", toJson v.numIndices),
        ("all", names v.all), ("ctors", names v.ctors), ("numNested", toJson v.numNested),
        ("isRec", toJson v.isRec), ("isUnsafe", toJson v.isUnsafe), ("isReflexive", toJson v.isReflexive)]
    | .ctorInfo v => [("induct", identityName v.induct), ("cidx", toJson v.cidx),
        ("numParams", toJson v.numParams), ("numFields", toJson v.numFields), ("isUnsafe", toJson v.isUnsafe)]
    | .recInfo v => [("all", names v.all), ("numParams", toJson v.numParams),
        ("numIndices", toJson v.numIndices), ("numMotives", toJson v.numMotives),
        ("numMinors", toJson v.numMinors), ("k", toJson v.k), ("isUnsafe", toJson v.isUnsafe),
        ("rules", toJson (v.rules.map fun r => Json.mkObj [
          ("ctor", identityName r.ctor), ("nfields", toJson r.nfields)]))]
  Json.mkObj (common ++ fields)

/-- Rule right-hand sides use the same normalized expression encoding as
types and values. Preserve the kernel's rule order. -/
private def ruleExpressions (c : ConstantInfo) : Array Json :=
  match c with
  | .recInfo v => v.rules.toArray.map fun r =>
    let e := r.rhs.instantiateLevelParams c.levelParams (canonicalLevels c.levelParams)
    let (e, _) := (normalizeExpression {} false e).run {}
    expressionIdentity c.levelParams.length e
  | _ => #[]

private def externEntry : ExternEntry → Json
  | .adhoc backend => tagged "adhoc" #[identityName backend]
  | .inline backend pattern => tagged "inline" #[identityName backend, toJson pattern]
  | .standard backend fn => tagged "standard" #[identityName backend, toJson fn]
  | .opaque => tagged "opaque"

/-- Selected compiler-facing extensions, as observed in the imported environment.
These are not kernel dependencies and do not describe already-generated IR. -/
private def compilerMetadata (env : Environment) (n : Name) : Json :=
  let target (n : Name) := Json.mkObj [("name", identityName n), ("display", toJson n.toString)]
  let optName (n : Option Name) := (n.map target).getD Json.null
  let inlineKind := (Compiler.getInlineAttribute? env n).map fun
    | .inline => "inline"
    | .noinline => "noinline"
    | .macroInline => "macro_inline"
    | .inlineIfReduce => "inline_if_reduce"
    | .alwaysInline => "always_inline"
  let csimp := (Compiler.CSimp.ext.getState env).map.find? n
  let projection := env.getProjectionFnInfo? n
  Json.mkObj [
    ("inline", toJson inlineKind),
    ("specialize", toJson (Compiler.getSpecializationArgs? env n)),
    ("nospecialize", toJson (Compiler.hasNospecializeAttribute env n)),
    ("weakSpecialize", toJson (Compiler.hasWeakSpecializeAttribute env n)),
    ("neverExtract", toJson (hasNeverExtractAttribute env n)),
    ("noncomputable", toJson (isNoncomputable env n)),
    ("markedMeta", toJson (isMarkedMeta env n)),
    ("extern", (getExternAttrData? env n |>.map fun d => toJson (d.entries.map externEntry)).getD Json.null),
    ("export", ((getExportNameFor? env n).map identityName).getD Json.null),
    ("implementedBy", optName (Compiler.getImplementedBy? env n)),
    ("csimp", (csimp.map fun e => Json.mkObj [("target", target e.toDeclName),
      ("theorem", target e.thmName)]).getD Json.null),
    ("csimpTheorem", toJson (Compiler.hasCSimpAttribute env n)),
    ("builtinInit", optName (getBuiltinInitFnNameFor? env n)),
    ("regularInit", optName (getRegularInitFnNameFor? env n)),
    ("ioUnitBuiltinInit", toJson (isIOUnitBuiltinInitFn env n)),
    ("ioUnitRegularInit", toJson (isIOUnitRegularInitFn env n)),
    ("projection", (projection.map fun p => Json.mkObj [("ctor", target p.ctorName),
      ("numParams", toJson p.numParams), ("index", toJson p.i),
      ("fromClass", toJson p.fromClass)]).getD Json.null)]

/-- Structural observation of the stored native IR. Do not hash the pretty
printer: it omits operands (e.g. reference-counting flags). -/
private partial def irType : IR.IRType → Json
  | .float => tagged "float"
  | .float32 => tagged "float32"
  | .uint8 => tagged "uint8"
  | .uint16 => tagged "uint16"
  | .uint32 => tagged "uint32"
  | .uint64 => tagged "uint64"
  | .usize => tagged "usize"
  | .erased => tagged "erased"
  | .object => tagged "object"
  | .tobject => tagged "tobject"
  | .tagged => tagged "tagged"
  | .void => tagged "void"
  | .struct n ts => tagged "struct" #[(n.map identityName).getD Json.null, toJson (ts.map irType)]
  | .union n ts => tagged "union" #[identityName n, toJson (ts.map irType)]

private def irArg : IR.Arg → Json
  | .var x => tagged "var" #[toJson x.idx]
  | .erased => tagged "erased"

private def irArgs (xs : Array IR.Arg) : Json := toJson (xs.map irArg)
private def irParams (xs : Array IR.Param) : Json :=
  toJson (xs.map fun x => #[toJson x.x.idx, toJson x.borrow, irType x.ty])
private def irCtor (i : IR.CtorInfo) : Json :=
  toJson #[identityName i.name, toJson i.cidx, toJson i.size, toJson i.usize, toJson i.ssize]

private def irExpr : IR.Expr → Json
  | .ctor i xs => tagged "ctor" #[irCtor i, irArgs xs]
  | .reset n x => tagged "reset" #[toJson n, toJson x.idx]
  | .reuse x i u xs => tagged "reuse" #[toJson x.idx, irCtor i, toJson u, irArgs xs]
  | .proj i x => tagged "proj" #[toJson i, toJson x.idx]
  | .uproj i x => tagged "uproj" #[toJson i, toJson x.idx]
  | .sproj n o x => tagged "sproj" #[toJson n, toJson o, toJson x.idx]
  | .fap n xs => tagged "fap" #[identityName n, irArgs xs]
  | .pap n xs => tagged "pap" #[identityName n, irArgs xs]
  | .ap x xs => tagged "ap" #[toJson x.idx, irArgs xs]
  | .box t x => tagged "box" #[irType t, toJson x.idx]
  | .unbox x => tagged "unbox" #[toJson x.idx]
  | .lit (.num n) => tagged "nat" #[toJson n]
  | .lit (.str s) => tagged "string" #[toJson s]
  | .isShared x => tagged "isShared" #[toJson x.idx]

/-- Flatten straight-line bodies using the compiler's own body decomposition;
only branches and join-point bodies nest. -/
private partial def irBody (b : IR.FnBody) : Json := Id.run do
  let (steps, terminal) := b.flatten
  let ins := steps.map fun
    | .vdecl x t e _ => tagged "vdecl" #[toJson x.idx, irType t, irExpr e]
    | .jdecl j xs v _ => tagged "jdecl" #[toJson j.idx, irParams xs, irBody v]
    | .set x i y _ => tagged "set" #[toJson x.idx, toJson i, irArg y]
    | .setTag x i _ => tagged "setTag" #[toJson x.idx, toJson i]
    | .uset x i y _ => tagged "uset" #[toJson x.idx, toJson i, toJson y.idx]
    | .sset x i o y t _ => tagged "sset" #[toJson x.idx, toJson i, toJson o, toJson y.idx, irType t]
    | .inc x n c p _ => tagged "inc" #[toJson x.idx, toJson n, toJson c, toJson p]
    | .dec x n c p _ => tagged "dec" #[toJson x.idx, toJson n, toJson c, toJson p]
    | .del x _ => tagged "del" #[toJson x.idx]
    | _ => panic! "IR flatten returned a terminal instruction"
  let term := match terminal with
    | .case n x t alts => tagged "case" #[identityName n, toJson x.idx, irType t, toJson (alts.map fun
      | .ctor i b => tagged "ctor" #[irCtor i, irBody b]
      | .default b => tagged "default" #[irBody b])]
    | .ret x => tagged "ret" #[irArg x]
    | .jmp j xs => tagged "jmp" #[toJson j.idx, irArgs xs]
    | .unreachable => tagged "unreachable"
    | _ => panic! "IR flatten returned a nonterminal instruction"
  return toJson (ins.push term)

private def irObservation (env : Environment) (d : IR.Decl) : Json :=
  let (payload, calls) := match d with
    | .fdecl _ xs t b i =>
      let calls := (IR.CollectUsedDecls.collectFnBody b env).run {} |>.2.order
      (tagged "function" #[irParams xs, irType t, irBody b,
        toJson i.maxJp, toJson i.maxVar, (i.sorryDep?.map identityName).getD Json.null], calls)
    | .extern _ xs t e => (tagged "extern" #[irParams xs, irType t,
        toJson (e.entries.map externEntry)], #[])
  let nameRecord (n : Name) := Json.mkObj [("name", identityName n), ("display", toJson n.toString)]
  Json.mkObj [("symbol", nameRecord d.name), ("payload", payload),
    ("calls", toJson ((calls.qsort Name.lt).map nameRecord))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def auditLoweredIR (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError m!"Missing IR module: {m}"
    -- In the private import environment Lean loads the actual .ir entries
    -- (legacy modules store the same extension entries in .olean).
    let decls := IR.declMapExt.getModuleIREntries env idx
    for d in decls.qsort (fun a b => Name.lt a.name b.name) do
      IO.println (Json.mkObj [("recordKind", toJson "ir-symbol"), ("module", toJson m.toString),
        ("observation", irObservation env d)]).compress
    IO.println (Json.mkObj [("recordKind", toJson "ir-module"), ("module", toJson m.toString),
      ("symbolCount", toJson decls.size), ("isModule", toJson env.header.moduleData[idx.toNat]!.isModule)]).compress

/-- A module is reusable only if every observed declaration has exactly one
stored origin, in its reported owner. Lean may merge duplicate theorem and
axiom entries from distinct imports, even when the owner's bytes are fixed. -/
private def intrinsicExpressionModules (env : Environment) (modules names : Array Name) : Array Name := Id.run do
  let selected : Std.HashSet Name := names.foldl (fun s n => s.insert n) {}
  let mut unique : Std.HashSet Name := {}
  let mut ambiguous : Std.HashSet Name := {}
  let mut safe : Std.HashSet Name := modules.foldl (fun s n => s.insert n) {}
  for i in [:env.header.moduleData.size] do
    let m := env.header.moduleNames[i]!
    for n in env.header.moduleData[i]!.constNames do
      if safe.contains m && (!selected.contains n || owner env n != some m) then
        safe := safe.erase m
      if selected.contains n then
        if unique.contains n || owner env n != some m then
          ambiguous := ambiguous.insert n
        unique := unique.insert n
  for n in names do
    unless unique.contains n && !ambiguous.contains n do
      if let some m := owner env n then
        safe := safe.erase m
  return modules.filter safe.contains

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def auditCatalog (modules : Array Name) (identities := false) (loweredIR := false)
    (observeOrigins := false) (reuseExpressions : Array Name := #[]) : CommandElabM Unit := do
  let env ← getEnv
  let names := catalog modules env
  if names.isEmpty then
    throwError "No first-party declarations found"
  let intrinsic := if observeOrigins then intrinsicExpressionModules env modules names else #[]
  let reused := intrinsic.filter reuseExpressions.contains
  let reusedSet : Std.HashSet Name := reused.foldl (fun s n => s.insert n) {}
  for n in names.qsort Name.lt do
    let some c := env.find? n | throwError m!"Missing declaration: {n}"
    let some m := owner env n | throwError m!"Missing owner: {n}"
    let typ ← liftTermElabM do Meta.ppExpr c.type
    let fields := [
      ("module", toJson m.toString),
      ("name", toJson n.toString),
      ("kind", toJson (declarationKind c)),
      ("privateName", toJson (n.toString.startsWith "_private.")),
      ("type", toJson typ.pretty)]
    let fields := if reusedSet.contains m then fields else
      fields ++ [("references", toJson ((refs c).map Name.toString))]
    let fields := if identities then
      let contextual := fields ++ [("kernelMetadata", kernelMetadata env c),
        ("compilerMetadata", compilerMetadata env n)]
      if reusedSet.contains m then contextual ++ [("hasValue", toJson (c.value? true).isSome)] else
        let (arity, t, v) := normalizedExpressions c (c.value? true)
        contextual ++ [("typeExpr", expressionIdentity arity t),
          ("valueExpr", (v.map (expressionIdentity arity)).getD Json.null),
          ("ruleExprs", toJson (ruleExpressions c))]
    else fields
    IO.println (Json.mkObj fields).compress
  if observeOrigins then
    IO.println (Json.mkObj [("recordKind", toJson "expression-scope"),
      ("intrinsicModules", toJson (intrinsic.map Name.toString)),
      ("reusedModules", toJson (reused.map Name.toString))]).compress
  if loweredIR then auditLoweredIR modules

/-! Schema 3 traverses external declarations as well as local declarations.
    Memoized adjacency is shared across roots, not across environments. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
def auditAcceptance (auditRoots : Array (String × Name)) (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  -- Bypass run_cmd's captured stdout/stderr for large exports. The
  -- default streams remain available for interactive use and small tests.
  let report ← match ← IO.getEnv "GIR_INSPECT_REPORT" with
    | some path => some <$> IO.FS.Handle.mk path .write
    | none => pure none
  let progress ← match ← IO.getEnv "GIR_INSPECT_PROGRESS" with
    | some path => some <$> IO.FS.Handle.mk path .write
    | none => pure none
  let emit (line : String) : IO Unit := do
    match report with
    | some h => h.putStrLn line
    | none => IO.println line
  let notify (line : String) : IO Unit := do
    match progress with
    | some h => h.putStrLn line; h.flush
    | none => IO.eprintln line
  notify s!"Acceptance inspector: cataloging {modules.size} repository modules"
  let mut lines : Array String := #["schema\t3"]
  let catalog := catalog modules env
  notify s!"Acceptance inspector: catalog contains {catalog.size} declarations"
  let mut catalogSet : Std.HashSet Name := {}
  for n in catalog.qsort Name.lt do
    catalogSet := catalogSet.insert n
    let some c := env.find? n | throwError m!"Missing catalog declaration: {n}"
    let some m := owner env n | throwError m!"Missing catalog module: {n}"
    lines := lines.push s!"decl\t{m}\t{n}\t{declarationKind c}"
  let mut adjacency : Std.HashMap Name (Array Name) := {}
  emit (String.intercalate "\n" lines.toList)
  lines := #[]
  for (tag, root) in auditRoots do
    notify s!"Acceptance inspector: starting {tag} ({root})"
    unless catalogSet.contains root do
      throwError m!"Missing repository audit root: {root}"
    lines := lines.push s!"root\t{tag}\t{root}"
    let mut pending := #[root]
    let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
    let mut localCount := 0
    let mut visited := 0
    while !pending.isEmpty do
      visited := visited + 1
      if visited % 5000 == 0 then
        notify s!"Acceptance inspector: {tag}, processed={visited}, pending={pending.size}, local={localCount}"
      let n := pending.back!
      pending := pending.pop
      let localNode := catalogSet.contains n
      if localNode then
        localCount := localCount + 1
        lines := lines.push s!"node\t{tag}\t{n}"
      let mut ds := #[]
      if let some cached := adjacency.get? n then
        ds := cached
      else
        let some c := env.find? n | throwError m!"Missing referenced declaration: {n}"
        ds := refs c
        adjacency := adjacency.insert n ds
      for d in ds do
        if localNode || catalogSet.contains d then
          lines := lines.push s!"edge\t{tag}\t{n}\t{d}"
        unless seen.contains d do
          seen := seen.insert d
          pending := pending.push d
      if lines.size >= 4096 then
        emit (String.intercalate "\n" lines.toList)
        lines := #[]
    let axs ← Lean.collectAxioms root
    let axNames := String.intercalate "," (axs.toList.map toString)
    lines := lines.push s!"summary\t{tag}\t{localCount}\t{seen.size}\t{axNames}"
    emit (String.intercalate "\n" lines.toList)
    lines := #[]
    notify s!"Acceptance inspector: completed {tag}, local={localCount}, total={seen.size}"
  if let some h := report then
    h.flush

end GIRInspect
