/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Derived from the existing ToTuring list and unary closures.
-/
import GIR.Complexity.Composition.PolyTWitnessListIndex
import Lean.Elab.Tactic
import Lean.Meta.Check
import Lean.Util.FoldConsts

namespace Groundwork.PolyTWitness
variable {α β γ ε : Type} [Enc α] [Enc β] [Enc γ] [Enc ε]

def take {n : α → Nat} {l : α → List β} (hn : PolyTWitness n)
    (hl : PolyTWitness l) : PolyTWitness (fun x => (l x).take (n x)) :=
  (reverse (drop (sub (length hl) hn) (reverse hl))).congr fun x => by
    have := List.take_reverse (xs := (l x).reverse) (i := n x)
    simpa using this.symm

def getD {n : α → Nat} {l : α → List β} {d : α → β}
    (hl : PolyTWitness l) (hn : PolyTWitness n) (hd : PolyTWitness d) :
    PolyTWitness (fun x => (l x).getD (n x) (d x)) :=
  (optionGetD (getElem? hl hn) hd).congr fun _ => List.getD_eq_getElem?_getD.symm

def boolIte {c : α → Bool} {f g : α → β}
    (hc : PolyTWitness c) (hf : PolyTWitness f) (hg : PolyTWitness g) :
    PolyTWitness (fun x => if c x then f x else g x) :=
  (cond' hc hf hg).congr fun x => by cases c x <;> rfl

def product {l : α → List β} {r : α → List γ}
    (hl : PolyTWitness l) (hr : PolyTWitness r) :
    PolyTWitness (fun x => (l x).product (r x)) :=
  let inner : PolyTWitness (fun p : α × β => (r p.1).map (fun c => (p.2,c))) :=
    map (f := fun (p : α × β) (c : γ) => (p.2,c))
      (prodMk (snd (fst id')) (snd id')) (comp hr (fst id'))
  (flatMap (f := fun x b => (r x).map (fun c => (b,c))) inner hl).congr fun _ => rfl

def range {f : α → Nat} (hf : UnaryWitness f) :
    PolyTWitness (fun x => List.range (f x)) :=
  (rangeLength hf).congr fun x => by rw [List.length_replicate]

def unary_of_length {l : α → List β} (hl : PolyTWitness l) :
    UnaryWitness (fun x => (l x).length) :=
  (map (const ()) hl).congr fun _ => List.map_const'

def unary_const (n : Nat) : UnaryWitness (fun _ : α => n) := const _

def unary_comp {A B : Type} [Enc A] [Enc B] {f : A → Nat} {g : B → A}
    (hf : UnaryWitness f) (hg : PolyTWitness g) : UnaryWitness (fun x => f (g x)) := comp hf hg

def unary_poly {f : α → Nat} (hf : UnaryWitness f) : PolyTWitness f :=
  (length hf).congr fun _ => List.length_replicate

def unary_add {f g : α → Nat} (hf : UnaryWitness f) (hg : UnaryWitness g) :
    UnaryWitness (fun x => f x+g x) :=
  (append hf hg).congr fun _ => List.replicate_append_replicate

def unary_mul {f g : α → Nat} (hf : UnaryWitness f) (hg : UnaryWitness g) :
    UnaryWitness (fun x => f x*g x) :=
  (flatMap (comp hg (fst id')) hf).congr fun x => by
    rw [List.flatMap_replicate,List.flatten_replicate_replicate]

def unary_of_le {f g : α → Nat} (hg : UnaryWitness g)
    (hf : PolyTWitness f) (h : ∀ c, f c ≤ g c) : UnaryWitness f :=
  (take hf hg).congr fun x => by rw [List.take_replicate,Nat.min_eq_left (h x)]

/-- A polynomial bound with its proof and numerical witness retained in Type.
The adapters allow a literal port of the original bounded-fold certificates. -/
structure Bound (P : (Nat → Nat) → Prop) where
  bound : Nat → Nat
  poly : PBWitness bound
  valid : P bound

def foldlBound {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ}
    (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x k, len (((l x).take k).foldl (g x) (a x)) ≤ t (len x))) :
    PolyTWitness (fun x => (l x).foldl (g x) (a x)) :=
  foldl hl ha hg b.poly b.valid

def foldlAddBound {l : α → List ε} {a : α → γ} {g : α → γ → ε → γ}
    (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × γ × ε => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x c, ∀ e ∈ l x, len (g x c e) ≤ len c + t (len x))) :
    PolyTWitness (fun x => (l x).foldl (g x) (a x)) :=
  foldl_add hl ha hg b.poly b.valid

def foldrBound {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ}
    (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x k, len (((l x).drop k).foldr (g x) (a x)) ≤ t (len x))) :
    PolyTWitness (fun x => (l x).foldr (g x) (a x)) :=
  foldr hl ha hg b.poly b.valid

def foldrAddBound {l : α → List ε} {a : α → γ} {g : α → ε → γ → γ}
    (hl : PolyTWitness l) (ha : PolyTWitness a)
    (hg : PolyTWitness fun p : α × ε × γ => g p.1 p.2.1 p.2.2)
    (b : Bound (fun t => ∀ x c, ∀ e ∈ l x, len (g x e c) ≤ len c + t (len x))) :
    PolyTWitness (fun x => (l x).foldr (g x) (a x)) :=
  foldr_add hl ha hg b.poly b.valid

private def seenStep [BEq β] (acc : List β) (e : β) : List β :=
  if acc.any (fun a => e == a) then acc else e :: acc

omit [Enc β] in
private theorem eraseDups_fold [BEq β] (xs : List β) (acc : List β) :
    List.eraseDupsBy.loop (· == ·) xs acc = (xs.foldl seenStep acc).reverse := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.eraseDupsBy.loop,List.foldl_cons,seenStep]
    cases h : acc.any (fun e => a == e) <;> simp_all

def eraseDups [BEq β] [LawfulBEq β] [DecidableEq β] [EqTWitness β]
    {l : α → List β} (hl : PolyTWitness l) :
    PolyTWitness (fun x => (l x).eraseDups) := by
  let step : PolyTWitness (fun p : List β × β => seenStep p.1 p.2) :=
    boolIte (any (f := fun p a => p.2 == a) (beq' (snd (fst id')) (snd id')) (fst id'))
      (fst id') (cons' (snd id') (fst id'))
  let h : PolyTWitness (fun x => (l x).foldl seenStep []) :=
    foldl_add (g := fun _ => seenStep) hl (const []) (comp step (snd id'))
      ((len_bound hl).polynomial.add (PBWitness.const 2)) (by
        intro x a e he
        have h := (len_le_of_mem he).trans ((len_bound hl).lengthBound x)
        unfold seenStep
        split
        · omega
        · rw [len_cons]; omega)
  exact (reverse h).congr fun x => (eraseDups_fold (l x) []).symm

end Groundwork.PolyTWitness

/-! Syntax-directed elaboration of the executable closures. The input
function is decomposed before choosing a rule. In particular, projections
never invent an unknown pair, and list callbacks retain their exact
curried function. Unsupported operations fail immediately. -/
namespace GIR.NumberedCompiler
open Lean Meta Elab Tactic

/-- Index named functions by the result types of existing certificates.
No attributes, declaration naming conventions, or maintained lists are needed.
Only public, safe, computable definitions are eligible. -/
private abbrev WitnessIndex := Std.HashMap Name (Array Name)

private def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | e => e

private def discoverWitnesses : MetaM WitnessIndex := do
  let env ← getEnv
  return env.constants.fold (fun acc n c =>
    let t := resultType c.type
    if t.getAppFn.isConstOf `Groundwork.PolyTWitness &&
        !isPrivateName n && !c.isUnsafe && !c.isPartial &&
        !Lean.isNoncomputable env n then
      match c, t.getAppArgs.back!.eta.getAppFn with
      | .defnInfo _, .const head _ => acc.insert head ((acc.getD head #[]).push n)
      | _, _ => acc
    else acc) ({} : WitnessIndex)

/-- Instantiate a candidate in an isolated metavariable scope. Infer
parameters from the complete witness type, synthesize remaining instance
arguments, and reject any unresolved data, proof or universe parameter. -/
private def instantiateWitness (n : Name) (f expected : Expr) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    let w ← mkConstWithFreshMVarLevels n
    let (args, bis, t) ← forallMetaTelescope (← inferType w)
    -- Unification may infer parameters from the function and its encodings.
    unless ← withReducible (isDefEq t expected) do return none
    for a in args, bi in bis do
      if bi.isInstImplicit && !(← a.mvarId!.isAssigned) then
        let ty ← instantiateMVars (← inferType a)
        let some inst ← synthInstance? ty | return none
        unless ← isDefEq a inst do return none
    let w ← instantiateMVars (mkAppN w args)
    if w.hasMVar then return none
    let t ← instantiateMVars (← inferType w)
    -- Do not turn definitional equality into an unrestricted search over
    -- other functions; retain the same named, eta-contracted expression.
    unless t.getAppArgs.back!.eta == f.eta do return none
    unless ← isDefEq t expected do return none
    return some w

/-- Prefer a local certificate. Multiple global aliases are accepted only
if the instantiated data-valued witnesses are definitionally equal. -/
private def findWitness (index : WitnessIndex) (f : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t ← whnf (← instantiateMVars d.type)
      if t.getAppFn.isConstOf `Groundwork.PolyTWitness then
        if ← withNewMCtxDepth (withReducible (isDefEq t.getAppArgs.back! f)) then
          return some d.toExpr
  let .const head _ := f.eta.getAppFn | return none
  let ns := index.getD head #[]
  if ns.isEmpty then return none
  let some expected ← observing? (mkAppM `Groundwork.PolyTWitness #[f]) | return none
  let mut found := #[]
  for n in ns.qsort Name.lt do
    if let some w ← instantiateWitness n f expected then
      found := found.push w
  match found.size with
  | 0 => return none
  | 1 => return some found[0]!
  | _ =>
    let first := found[0]!
    for w in found do
      unless ← withNewMCtxDepth (isDefEq first w) do
        throwError "numbered compiler: ambiguous witnesses for {f}; supply an explicit local certificate"
    return some first

private def witnessName (s : String) : Name :=
  Name.str `Groundwork.PolyTWitness s

private def applyNamed (n : Name) (named : List (Name × Expr))
    (args : Array Expr) (stopBefore : Option Name := none) : MetaM Expr := do
  let ci ← getConstInfo n
  let opts ← forallTelescope ci.type fun bs _ => do
    let mut opts := #[]
    let mut j := 0
    for b in bs do
      let d ← b.fvarId!.getDecl
      if stopBefore == some d.userName then break
      if let some e := named.lookup d.userName then
        opts := opts.push (some e)
      else if d.binderInfo.isExplicit && j < args.size then
        opts := opts.push (some args[j]!)
        j := j+1
      else
        opts := opts.push none
    if j != args.size then throwError "unconsumed arguments for {n}"
    return opts
  mkAppOptM n opts

private def lastArgs (e : Expr) (n : Nat) : Array Expr :=
  let a := e.getAppArgs
  a.extract (a.size-n) a.size

private def decision (p : Expr) : MetaM Expr := mkAppM ``Decidable.decide #[p]

/-- Select a local data-valued growth certificate by its complete type.
Neither missing nor competing resource bounds are silently guessed. -/
private def completeFold (partials : Array Expr) : MetaM Expr := do
  let mut candidates := #[]
  for partialApp in partials do
    let .forallE _ expected _ _ ← whnf (← inferType partialApp)
      | throwError "numbered compiler: malformed fold rule"
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if d.type.consumeMData.getAppFn.isConstOf `Groundwork.PolyTWitness.Bound then
          if ← withNewMCtxDepth (isDefEq d.type expected) then
            candidates := candidates.push (mkApp partialApp d.toExpr)
  match candidates.size with
  | 0 => throwError "numbered compiler: fold requires a local polynomial growth certificate (Bound)"
  | 1 => return candidates[0]!
  | _ => throwError "numbered compiler: ambiguous fold growth certificates; retain only the intended Bound"

private partial def build (registered : WitnessIndex) (x body : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel == 0 then throwError "numbered compiler: expression too deep"
  let body ← instantiateMVars body
  let body := body.headBeta.consumeMData
  let A ← inferType x
  let recu := fun e => build registered x e (fuel-1)
  let call := fun n (es : Array Expr) => do
    mkAppM (witnessName n) (← es.mapM recu)
  let unary := fun n => call n (lastArgs body 1)
  let binary := fun n => call n (lastArgs body 2)
  let binaryRev := fun n => do
    let a := lastArgs body 2
    call n #[a[1]!, a[0]!]
  let B ← inferType body
  if body == x then
    return ← applyNamed (witnessName "id'") [(`α,A)] #[]
  if !body.containsFVar x.fvarId! then
    return ← applyNamed (witnessName "const") [(`α,A),(`β,B)] #[body]
  -- Reuse exact certificates, then factor an application into the
  -- already-certified outer function and a recursively compiled argument.
  -- In particular, do not unfold the outer function just to rediscover
  -- its machine, label codes and resource certificate.
  let f ← mkLambdaFVars #[x] body
  if let some w ← findWitness registered f then return w
  if let .app fn arg := body then
    if !fn.containsFVar x.fvarId! then
      if let some w ← findWitness registered fn then
        return ← mkAppM (witnessName "comp") #[w, ← recu arg]
  let callback := fun n (cb l : Expr) => do
    let cbTy ← whnf (← inferType cb)
    let .forallE _ C _ _ := cbTy | throwError "expected callback, got {cb}"
    let pair ← mkAppM `Prod #[A,C]
    let w ← withLocalDeclD `p pair fun p => do
      let a ← mkAppM `Prod.fst #[p]
      let b ← mkAppM `Prod.snd #[p]
      build registered p ((mkApp cb b).headBeta.replaceFVar x a) (fuel-1)
    applyNamed (witnessName n) [(`f, ← mkLambdaFVars #[x] cb)] #[w, ← recu l]
  let cbLast := fun n => do
    let a := lastArgs body 2
    callback n a[0]! a[1]!
  let cbRev := fun n => do
    let a := lastArgs body 2
    callback n a[1]! a[0]!
  let decideOp := fun p => do
    let a := p.getAppArgs
    let pn := p.getAppFn
    let int ← if a.size >= 2 then
      pure ((← whnf (← inferType a[a.size-2]!)).isConstOf `Int)
      else pure false
    if pn.isConstOf `LT.lt || pn.isConstOf `Nat.lt || pn.isConstOf `Int.lt then
      call (if int then "decide_ltZ" else "decide_lt") (lastArgs p 2)
    else if pn.isConstOf `LE.le || pn.isConstOf `Nat.le || pn.isConstOf `Int.le then
      call (if int then "decide_leZ" else "decide_le") (lastArgs p 2)
    else if pn.isConstOf `Eq then
      call "decide_eq" (lastArgs p 2)
    else if pn.isConstOf `Ne then
      call "decide_ne" (lastArgs p 2)
    else if pn.isConstOf `And || pn.isConstOf `Or then
      let p₁ := a[0]!
      let p₂ := a[1]!
      applyNamed (witnessName (if pn.isConstOf `And then "decide_and" else "decide_or"))
        [(`p, ← mkLambdaFVars #[x] p₁),(`q, ← mkLambdaFVars #[x] p₂)]
        #[← recu (← decision p₁), ← recu (← decision p₂)]
    else if pn.isConstOf `Not then
      let p₁ := a.back!
      applyNamed (witnessName "decide_not") [(`p, ← mkLambdaFVars #[x] p₁)]
        #[← recu (← decision p₁)]
    else
      throwError "numbered compiler: unsupported decision {p}"
  match body with
  | .letE _ _ v b _ => recu (b.instantiate1 v)
  | .proj _ i e => call (if i == 0 then "fst" else "snd") #[e]
  | _ =>
    match body.getAppFn with
    | .const n _ =>
      match n with
      | `Prod.fst => unary "fst"
      | `Prod.snd => unary "snd"
      | `Prod.mk => binary "prodMk"
      | `Option.some => unary "some'"
      | `Sum.inl =>
        let tys := B.getAppArgs
        applyNamed (witnessName "inl'") [(`γ,tys[1]!)] #[← recu body.getAppArgs.back!]
      | `Sum.inr =>
        let tys := B.getAppArgs
        applyNamed (witnessName "inr'") [(`β,tys[0]!)] #[← recu body.getAppArgs.back!]
      | `Sum.elim =>
        let args := lastArgs body 3
        let f := args[0]!
        let g := args[1]!
        let s := args[2]!
        if f.containsFVar x.fvarId! || g.containsFVar x.fvarId! then
          throwError "numbered compiler: sum branches capture the input"
        let branch := fun fn => do
          let .forallE _ T _ _ ← whnf (← inferType fn)
            | throwError "numbered compiler: expected unary sum branch"
          withLocalDeclD `branch T fun z => build registered z (mkApp fn z) (fuel-1)
        let w ← mkAppM (witnessName "sumCore") #[← branch f, ← branch g]
        if s == x then return w
        mkAppM (witnessName "comp") #[w, ← recu s]
      | `List.cons => binary "cons'"
      | `HAdd.hAdd | `Nat.add | `Int.add => binary (if B.isConstOf `Int then "addZ" else "add")
      | `HSub.hSub | `Nat.sub | `Int.sub => binary (if B.isConstOf `Int then "subZ" else "sub")
      | `HMul.hMul | `Nat.mul | `Int.mul => binary (if B.isConstOf `Int then "mulZ" else "mul")
      | `HDiv.hDiv | `Nat.div => binary "div"
      | `HMod.hMod | `Nat.mod => binary "mod"
      | `Neg.neg | `Int.neg => unary "negZ"
      | `Nat.succ => call "add" #[body.getAppArgs.back!, mkNatLit 1]
      | `Nat.pred => unary "pred"
      | `Min.min | `Nat.min => binary "min'"
      | `Max.max | `Nat.max => binary "max'"
      | `Nat.bits => unary "bits"
      | `Nat.log2 => unary "log2'"
      | `Nat.size => unary "size'"
      | `Nat.testBit => binary "testBit"
      | `Int.ofNat | `NatCast.natCast => unary "natCast"
      | `Int.toNat => unary "toNat"
      | `Int.natAbs => unary "natAbs"
      | `Bool.toNat => unary "toNat'"
      | `Bool.and => binary "and'"
      | `Bool.or => binary "or'"
      | `Bool.not => unary "not'"
      | `Bool.xor => binary "xor'"
      | `BEq.beq => binary "beq'"
      | `bne => binary "bne'"
      | ``Decidable.decide => decideOp body.getAppArgs[0]!
      | `Decidable.rec =>
        -- The actual core expansion of decide can appear after unfolding a
        -- client definition. Accept only its canonical Boolean observation;
        -- arbitrary dependent recursors are not compiler rules.
        let d := body.getAppArgs.back!
        let t ← whnf (← inferType d)
        unless t.getAppFn.isConstOf ``Decidable do
          throwError "numbered compiler: malformed Decidable.rec {body}"
        let p := t.getAppArgs[0]!
        let expected := mkApp2 (mkConst ``Decidable.decide) p d
        unless ← isDefEq body expected do
          throwError "numbered compiler: unsupported dependent decision {body}"
        decideOp p
      | `cond | `Bool.cond => call "cond'" (lastArgs body 3)
      | `ite =>
        let a := body.getAppArgs
        let p := a[1]!
        applyNamed (witnessName "ite'") [(`c,← mkLambdaFVars #[x] p)]
          #[← recu (← decision p), ← recu a[3]!, ← recu a[4]!]
      | `List.foldl | `List.foldr =>
        let left := body.getAppFn.isConstOf `List.foldl
        let args := body.getAppArgs
        unless args.size == 5 do throwError "numbered compiler: expected a fully applied list fold"
        let cb := args[2]!
        let init := args[3]!
        let l := args[4]!
        let C ← inferType init
        let lt ← whnf (← inferType l)
        unless lt.isAppOfArity `List 1 do throwError "numbered compiler: expected list fold"
        let E := lt.getAppArgs[0]!
        let P ← mkAppM `Prod #[A, ← mkAppM `Prod (if left then #[C,E] else #[E,C])]
        let w ← withLocalDeclD `p P fun p => do
          let a ← mkAppM `Prod.fst #[p]
          let rest ← mkAppM `Prod.snd #[p]
          let b ← mkAppM `Prod.fst #[rest]
          let c ← mkAppM `Prod.snd #[rest]
          build registered p ((mkApp2 cb b c).headBeta.replaceFVar x a) (fuel-1)
        let named := [(`g, ← mkLambdaFVars #[x] cb)]
        let ws := #[← recu l, ← recu init, w]
        let p ← applyNamed (witnessName (if left then "foldlBound" else "foldrBound")) named ws (some `b)
        let q ← applyNamed (witnessName (if left then "foldlAddBound" else "foldrAddBound")) named ws (some `b)
        completeFold #[p,q]
      | `List.length => unary "length"
      | `List.sum => unary "sum"
      | `List.headD => binary "headD"
      | `List.head? => unary "head?"
      | `List.tail => unary "tail"
      | `List.getLast? => unary "getLast?"
      | `List.isEmpty => unary "isEmpty"
      | `List.reverse => unary "reverse"
      | `List.append | `HAppend.hAppend => binary "append"
      | `List.zip => binary "zip"
      | `List.zipIdx => call "zipIdx" #[body.getAppArgs[1]!]
      | `List.flatten => unary "flatten"
      | `List.take => binary "take"
      | `List.drop => binary "drop"
      | `List.getD => call "getD" (lastArgs body 3)
      | `List.getElem? => binary "getElem?"
      | `getElem? | `GetElem?.getElem? =>
        let a := body.getAppArgs
        call "getElem?" #[a[a.size-2]!, a.back!]
      | `Option.getD => binary "optionGetD"
      | `Option.isSome => unary "optionIsSome"
      | `Option.isNone => unary "optionIsNone"
      | `Option.map => cbLast "optionMap"
      | `Option.bind => cbRev "optionBind"
      | `List.map => cbLast "map"
      | `List.flatMap => cbLast "flatMap"
      | `List.filter => cbLast "filter"
      | `List.filterMap => cbLast "filterMap"
      | `List.any => cbRev "any"
      | `List.all => cbRev "all"
      | `List.find? => cbLast "find?"
      | `List.countP => cbLast "countP"
      | `List.takeWhile => cbLast "takeWhile"
      | `List.count => binary "count"
      | `List.idxOf => binary "idxOf"
      | `List.contains => binaryRev "contains"
      | `List.product => binary "product"
      | `List.eraseDups => unary "eraseDups"
      | `List.range =>
        let n := body.getAppArgs.back!
        if n.getAppFn.isConstOf `List.length then
          mkAppM (witnessName "range")
            #[← mkAppM (witnessName "unary_of_length") #[← recu n.getAppArgs.back!]]
        else
          throwError "numbered compiler: range requires an explicit unary bound"
      | _ =>
        if let some e ← unfoldDefinition? body then recu e
        else throwError "numbered compiler: unsupported operation {n} in {body}"
    | _ => throwError "numbered compiler: unsupported expression {body}"

/-- Expose a concrete machine's operation without unfolding the named
function it uses. Follow structure updates that preserve an earlier field. -/
private def machineFunction (f : Expr) : MetaM Expr := do
  let mut f := f.consumeMData
  for _ in [:32] do
    if f.getAppFn.isConstOf `Groundwork.Stepped.init ||
        f.getAppFn.isConstOf `Groundwork.Stepped.step ||
        f.getAppFn.isConstOf `Groundwork.Stepped.out then
      let m ← whnf f.getAppArgs.back!
      if m.getAppFn.isConstOf `Groundwork.Stepped.mk then
        let args := m.getAppArgs
        let offset := if f.getAppFn.isConstOf `Groundwork.Stepped.init then 3
          else if f.getAppFn.isConstOf `Groundwork.Stepped.step then 2 else 1
        f := args[args.size-offset]!.consumeMData
      else return f
    else return f
  throwError "numbered compiler: machine projection too deep"

/-- The normal tactic and migration audit use the same function synthesis. -/
private def synthesizeFunction (index : WitnessIndex) (t : Expr) : MetaM Expr := do
  let t ← whnf t
  unless t.getAppFn.isConstOf `Groundwork.PolyTWitness do
    throwError "expected PolyTWitness goal"
  let f ← machineFunction t.getAppArgs.back!
  let .forallE _ A _ _ ← whnf (← inferType f) | throwError "expected unary function"
  let w ← withLocalDeclD `x A fun x => build index x (mkApp f x)
  unless ← isDefEq (← inferType w) t do throwError "synthesized witness type mismatch"
  return ← instantiateMVars w

/-- Share the certificate index across all three machine fields. -/
private def synthesizeMachine (index : WitnessIndex) (t : Expr) : MetaM Expr := do
  let t ← whnf t
  unless t.isAppOfArity `Groundwork.IsPolyTWitness 5 do
    throwError "expected IsPolyTWitness goal"
  let a := t.getAppArgs
  let M := a[4]!
  let σ ← mkAppM `Groundwork.Stepped.σ #[M]
  let sz ← mkAppM `Groundwork.Stepped.sz #[M]
  let enc ← synthInstance (mkApp (mkConst `Groundwork.Enc) (← whnf σ))
  let carried ← synthInstance (mkAppN (mkConst `Groundwork.Carried) #[← whnf σ, enc, ← whnf sz])
  let init ← mkAppM `Groundwork.Stepped.init #[M]
  let step ← mkAppM `Groundwork.Stepped.step #[M]
  let out ← mkAppM `Groundwork.Stepped.out #[M]
  let O ← mkAppM `Option #[a[1]!]
  let outEnc ← synthInstance (mkApp (mkConst `Groundwork.Enc) O)
  let W := mkConst `Groundwork.PolyTWitness
  let i ← synthesizeFunction index (mkAppN W #[a[0]!, σ, a[2]!, enc, init])
  let s ← synthesizeFunction index (mkAppN W #[σ, σ, enc, enc, step])
  let o ← synthesizeFunction index (mkAppN W #[σ, O, enc, outEnc, out])
  let parent ← mkAppOptM `Groundwork.SteppedWitness.mk
    (#[some W] ++ a.map some ++ #[some enc, some carried, some i, some s, some o])
  let w ← mkAppOptM `Groundwork.IsPolyTWitness.mk (a.map some ++ #[some parent])
  unless ← isDefEq (← inferType w) t do throwError "synthesized machine type mismatch"
  return ← instantiateMVars w

elab "numbered_fun" : tactic => liftMetaTactic fun g => g.withContext do
  let w ← synthesizeFunction (← discoverWitnesses) (← g.getType)
  g.assign w
  pure []

elab "derive_machine" : tactic => liftMetaTactic fun g => g.withContext do
  let w ← synthesizeMachine (← discoverWitnesses) (← g.getType)
  g.assign w
  pure []

/-- Audit only: a candidate is built using witnesses directly referenced by
its original declaration. Exclude all other global witnesses, notably the
candidate itself and any later aliases. Check equality in the kernel. -/
private def auditOne (index : WitnessIndex) (c : ConstantInfo) : MetaM String := do
  let deps := c.getUsedConstantsAsSet
  let restricted := index.fold (fun acc k ns =>
    acc.insert k (ns.filter fun n => n != c.name && deps.contains n)) ({} : WitnessIndex)
  forallTelescope c.type fun xs t => do
    let old := mkAppN (mkConst c.name (c.levelParams.map Level.param)) xs
    let new ← if t.getAppFn.isConstOf `Groundwork.IsPolyTWitness then
      synthesizeMachine restricted t else synthesizeFunction restricted t
    if new.hasMVar then throwError "unresolved metavariables"
    -- Check new dependencies transitively, including implicit instances and
    -- types. Reject any direct or indirect reference to the original.
    let env ← getEnv
    let mut seen : NameSet := {}
    let mut pending := new.getUsedConstants.toList
    while let n :: rest := pending do
      pending := rest
      if n == c.name then throwError "candidate depends on original declaration"
      if !seen.contains n then
        seen := seen.insert n
        if !deps.contains n then
          if let some ci := env.find? n then
            for ref in ci.getUsedConstantsAsSet do
              pending := ref :: pending
    unless ← isDefEq old new do return "different"
    let eq ← mkEq old new
    let proof ← mkExpectedTypeHint (← mkEqRefl old) eq
    checkWithKernel (← mkLambdaFVars xs proof)
    return "equivalent"

/-- Deterministic, paginated report; never rewrites source or asserts that an
imported-environment experiment is a source-level migration qualification. -/
elab "#audit_witnesses " ns:ident offset:num count:num : command => do
  Elab.Command.liftTermElabM do
    let env ← getEnv
    let names := env.constants.fold (fun acc n c =>
      let t := resultType c.type
      if ns.getId.isPrefixOf n && !isPrivateName n && !c.isUnsafe && !c.isPartial &&
          !Lean.isNoncomputable env n &&
          (t.getAppFn.isConstOf `Groundwork.PolyTWitness ||
            t.getAppFn.isConstOf `Groundwork.IsPolyTWitness) then
        match c with | .defnInfo _ => acc.push n | _ => acc
      else acc) (#[] : Array Name)
    let names := names.qsort Name.lt
    let index ← discoverWitnesses
    for n in names.extract offset.getNat (offset.getNat + count.getNat) do
      let c ← getConstInfo n
      let (status, detail) ← Core.withCurrHeartbeats do
        try return (← withNewMCtxDepth (auditOne index c), "")
        catch e => return ("failed", ← e.toMessageData.toString)
      let moduleName := (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!.toString
      IO.println (Json.mkObj [("name", toJson n.toString), ("module", toJson moduleName),
        ("status", toJson status), ("detail", toJson detail)]).compress
    IO.println (Json.mkObj [("total", toJson names.size), ("offset", toJson offset.getNat), ("count", toJson count.getNat)]).compress

/-- Targeted regression for the same migration audit used by the report. -/
elab "#assert_witness_synthesis " n:ident expected:str : command => do
  Elab.Command.liftTermElabM do
    let c ← getConstInfo n.getId
    let index ← discoverWitnesses
    let (status, detail) ← Core.withCurrHeartbeats do
      try return (← withNewMCtxDepth (auditOne index c), "")
      catch e => return ("failed", ← e.toMessageData.toString)
    unless status == expected.getString do
      throwError "witness synthesis audit: expected {expected.getString}, got {status}: {detail}"

/-- Check the old and proposed RHS in the actual declaration context.
The temporary trial returns the replacement only after kernel equality. -/
syntax (name := checkedWitness) "checked_witness% " "(" term ")" "(" term ")" : term
@[term_elab checkedWitness] def elabCheckedWitness : Term.TermElab := fun stx expected? => do
  let some expected := expected? | throwError "witness type required"
  -- Elaborate the replacement first, so the old body cannot affect its search.
  let after ← Term.elabTermEnsuringType stx[2] (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let after ← instantiateMVars after
  if after.hasMVar || after.hasSorry then throwError "synthesized witness is incomplete"
  let before ← Term.elabTermEnsuringType stx[5] (some expected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let before ← instantiateMVars before
  if before.hasMVar || before.hasSorry then throwError "original witness is incomplete"
  unless ← isDefEq before after do throwError "synthesized witness differs from original"
  let eq ← mkEq before after
  let mut locals := #[]
  for d in ← getLCtx do
    locals := locals.push d.toExpr
  checkWithKernel (← mkLambdaFVars locals (← mkExpectedTypeHint (← mkEqRefl before) eq))
  return after

/-- Locate a simple definition RHS using fresh declaration ranges and Lean's
command parser. Skip unsupported forms instead of searching for `:=` in text. -/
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
  let t := resultType ci.type
  let tacticName ← if t.getAppFn.isConstOf `Groundwork.PolyTWitness then pure "numbered_fun"
    else if t.getAppFn.isConstOf `Groundwork.IsPolyTWitness then pure "derive_machine"
    else throwError "not a witness declaration"
  return Json.mkObj [("name", toJson ci.name.toString),
    ("start", toJson (start.byteIdx + range.start.byteIdx)),
    ("stop", toJson (start.byteIdx + range.stop.byteIdx)),
    ("tactic", toJson tacticName)]

elab "#locate_witness_body " n:ident : command => do
  Elab.Command.liftTermElabM do
    let row ← try locateBody n.getId
      catch e => pure (Json.mkObj [("name", toJson n.getId.toString),
        ("error", toJson (← e.toMessageData.toString))])
    IO.println ("GIR_WITNESS_RANGE " ++ row.compress)

end GIR.NumberedCompiler
