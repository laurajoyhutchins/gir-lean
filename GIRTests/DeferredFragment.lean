import GIR.Complexity.Composition.DeferredFragment
import ToTuring.TM.Stacks

namespace GIRTests.DeferredFragment
open Groundwork.TM Turing

abbrev D := DeferredFrag (fun _ : Stk => Sym) (Option Sym)

def eager : Nat → Fr
  | 0 => Frag.ofStmt .halt
  | n+1 => let P := eager n; P.seq P

def deferred : Nat → D
  | 0 => DeferredFrag.ofStmt .halt
  | n+1 => let P := deferred n; P.seq P

theorem force_deferred (n : Nat) : (deferred n).force = eager n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [deferred, eager, DeferredFrag.force_seq, ih]

@[noinline] def getEager (n : Nat) : Fr := eager n
@[noinline] def getDeferred (n : Nat) : D := deferred n

def benchmark (depth : Nat) : IO Unit := do
  let start ← IO.monoMsNow
  let P := getEager depth
  let first := P.m P.entry
  let tag := match first with | .goto _ => true | _ => false
  let built ← IO.monoMsNow
  let Q := getDeferred depth
  let first' := Q.m Q.entry
  let tag' := match first' with | .goto _ => true | _ => false
  let built' ← IO.monoMsNow
  unless tag == tag' do throw (IO.userError "entry mismatch")
  let count := Fintype.card P.Λ
  let count' := @Fintype.card Q.Λ (Q.finiteLabels ())
  unless count == 2^depth && count' == count do
    throw (IO.userError "finite enumeration mismatch")
  let finish ← IO.monoMsNow
  IO.println s!"depth={depth} labels={count}: eager={built-start}ms deferred={built'-built}ms deferred enumeration/count={finish-built'}ms"

#eval benchmark 8
#eval benchmark 12
#eval benchmark 16

end GIRTests.DeferredFragment
