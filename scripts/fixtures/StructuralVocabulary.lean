import StructuralScore
open Lean LeanVerification.Structural

-- The original eager lexical vocabulary, retained only in this regression.
private def components (s : String) : Array String := Id.run do
  let mut parts := #[]
  let mut part := ""
  let mut quoted := false
  for ch in s.toList do
    if ch == '«' then quoted := true
    if ch == '.' && !quoted then
      parts := parts.push part
      part := ""
    else
      part := part.push ch
      if ch == '»' then quoted := false
  return parts.push part
private def join (parts : Array String) : String := String.intercalate "." parts.toList
private def eager (env : Environment) (importedOnly := false) : Vocabulary :=
  env.constants.fold (fun acc n _ => Id.run do
    if importedOnly && !env.isImportedConst n then return acc
    let parts := components n.toString
    let mut acc := acc
    for i in [:parts.size] do
      acc := acc.insert (join (parts.extract i parts.size))
    return acc) ({} : Vocabulary)

unsafe def testVocabulary : IO Unit := do
  let mut env ← mkEmptyEnvironment
  let decls := #[`Root.A.b, `Root.A.c, `Other.B.c, `Outer.α.β,
    Name.str `Root.A "with.dot", Name.str `Root.A "quoted space",
    Name.str `Root.A "a»b", Name.str `Root.A "a«b",
    Name.num `Root.A 7, Name.str (Name.str `Root "unclosed«") "last",
    Name.str (Name.str `Root "mixed».") "end", Name.str `Root ""]
  for n in decls do
    let .ok next := env.addDeclCore 1000000 1024 (.axiomDecl {name := n, levelParams := [], type := mkSort .zero, isUnsafe := false}) none
      | throw (IO.userError s!"failed synthetic declaration {n}")
    env := next
  let samples := decls ++ #[`A.b, `A.b.field, `Root.A.missing, `B.c.field,
    `no.such.name, `α.β, Name.str `A "with.dot", Name.str `A "quoted space",
    Name.num `A 7, Name.str `Root.A "", `single]
  let cmds := samples.map mkIdent
  for importedOnly in [false, true] do
    let old := eager env importedOnly
    let new := vocabularyFor env cmds importedOnly
    for name in samples do
      let parts := components name.toString
      for i in [2:parts.size+1] do
        let q := join (parts.extract 0 i)
        unless old.contains q == new.contains q do
          throw (IO.userError s!"vocabulary differs for {q}")
    let .ok a := count old cmds | throw (IO.userError "old count failed")
    let .ok b := count new cmds | throw (IO.userError "new count failed")
    unless a == b do throw (IO.userError "score differs")
  IO.println "exact vocabulary and score differential passed"

#eval testVocabulary
