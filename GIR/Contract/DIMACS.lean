import GIR.Contract.Specification

/-! Strict DIMACS CNF input adapter. DIMACS indices are one-based; the
contract uses Fin n. Keep all declared variables, signs and multiplicities. -/
namespace GIR.Contract.DIMACS
open GIR.Contract.V1

private def words (line : String) : List String :=
  ((String.ofList (line.toList.map fun c => if c.isWhitespace then ' ' else c)).splitOn " ").filter
    (fun s => !s.isEmpty)

private def tokens (text : String) : List String :=
  (text.splitOn "\n").flatMap fun line =>
    let ws := words line
    if ws.head? == some "c" then [] else ws

private def clauses (n : Nat) :
    List String → List (Fin n × Bool) → List (List (Fin n × Bool)) →
      Except String (List (List (Fin n × Bool)))
  | [], current, done =>
    if current.isEmpty then .ok done.reverse else .error "unterminated clause"
  | token :: rest, current, done => do
    let some z := token.toInt? | throw s!"invalid literal: {token}"
    if z == 0 then
      clauses n rest [] (current.reverse :: done)
    else
      let j := z.natAbs - 1
      if h : j < n then
        clauses n rest ((⟨j, h⟩, decide (0 < z)) :: current) done
      else
        throw s!"literal outside declared variable range: {token}"

def parse (text : String) : Except String CNF := do
  match tokens text with
  | "p" :: "cnf" :: ns :: ms :: rest =>
    let some n := ns.toNat? | throw "invalid variable count"
    let some m := ms.toNat? | throw "invalid clause count"
    let cs ← clauses n rest [] []
    if cs.length == m then
      return ⟨n, cs⟩
    else
      throw s!"declared {m} clauses, parsed {cs.length}"
  | _ => throw "expected DIMACS p cnf header"

end GIR.Contract.DIMACS
