import GIRHostResult

/-! Read a framed list of Boolean digits onto the actual Boolean I/O stack.
The source frame contains only brackets and the digits. A reverse pass
ensures the first digit remains at the top of the output stack. -/
namespace Groundwork.WordOutput
open TM Turing Host

def digit : Sym → Option Bool
  | .bit b => some b
  | _ => none

def digits (w : List Sym) : List Bool := w.filterMap digit

def isDigit : Option Sym → Bool
  | some (.bit _) => true
  | _ => false

def value : Option Sym → Bool
  | some (.bit b) => b
  | _ => false

def scanQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .main) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.branch isDigit
        (.push (some .a) (fun s => s.getD .L) <| .load (fun _ => none) <| .goto fun _ => ())
        (.load (fun _ => none) <| .goto fun _ => ()))
      .halt

def scan : FrIO := Frag.loop scanQ skip

theorem scan_nil (A : List Sym) : TM2.stepAux scanQ none (withIO [] (st [] A [] [])) =
    ⟨none,none,withIO [] (st [] A [] [])⟩ := by simp [scanQ,TM2.stepAux]

theorem scan_cons (s : Sym) (w A : List Sym) : TM2.stepAux scanQ none (withIO [] (st (s::w) A [] [])) =
    ⟨some (),none,withIO [] (st w ((digit s).elim A (fun b => .bit b :: A)) [] [])⟩ := by
  cases s <;> simp [scanQ,isDigit,digit,TM2.stepAux]

theorem scan_runs : ∀ (w A : List Sym), scan.Runs none (withIO [] (st w A [] [])) (2*w.length+1)
    (withIO [] (st [] ((digits w).reverse.map Sym.bit ++ A) [] [])) := by
  intro w
  induction w with
  | nil => intro A; exact Frag.loop_runs_exit (scan_nil A)
  | cons s w ih =>
    intro A
    have h := Frag.loop_runs_iter (scan_cons s w A) (skip_runs _) (ih ((digit s).elim A (fun b => .bit b :: A)))
    cases s <;> simpa [scan,digits,digit,List.filterMap_cons,List.reverse_cons,List.append_assoc,List.length_cons, Nat.mul_add, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def emitQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .a) (fun _ o => o) <|
    .branch (fun s => s.isSome)
      (.push none value <| .load (fun _ => none) <| .goto fun _ => ())
      .halt

def emit : FrIO := Frag.loop emitQ skip

theorem emit_nil (W : List Bool) : TM2.stepAux emitQ none (withIO W (st [] [] [] [])) =
    ⟨none,none,withIO W (st [] [] [] [])⟩ := by simp [emitQ,TM2.stepAux]

theorem emit_cons (b : Bool) (w W : List Bool) : TM2.stepAux emitQ none (withIO W (st [] ((b::w).map Sym.bit) [] [])) =
    ⟨some (),none,withIO (b::W) (st [] (w.map Sym.bit) [] [])⟩ := by
  simp [emitQ,value,TM2.stepAux]

theorem emit_runs : ∀ (w W : List Bool), emit.Runs none (withIO W (st [] (w.map Sym.bit) [] [])) (2*w.length+1)
    (withIO (w.reverse ++ W) (st [] [] [] [])) := by
  intro w
  induction w with
  | nil => intro W; exact Frag.loop_runs_exit (emit_nil W)
  | cons b w ih =>
    intro W
    have h := Frag.loop_runs_iter (emit_cons b w W) (skip_runs _) (ih (b::W))
    simpa [emit,List.reverse_cons,List.append_assoc,List.length_cons,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

def output : FrIO := scan.seq emit

theorem output_within (w : List Sym) : output.Within (withIO [] (st w [] [] [])) (4*w.length+2)
    (withIO (digits w) (st [] [] [] [])) := by
  have hscan := scan_runs w []
  simp only [List.append_nil] at hscan
  have h := Frag.seq_runs hscan (emit_runs (digits w).reverse [])
  simp only [List.append_nil,List.reverse_reverse] at h
  have hd : (digits w).length ≤ w.length := List.length_filterMap_le _ _
  refine ⟨_,?_,h⟩
  simp only [List.length_reverse]
  omega

theorem digits_wd (w : List Bool) : digits (wd w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [wd_cons,wd_bool]
    change List.filterMap digit (.L :: (.bit b :: (wd w ++ [.R]))) = b :: w
    simp only [List.filterMap_cons, digit, List.filterMap_append, List.filterMap_nil, List.append_nil]
    exact congrArg (List.cons b) ih

theorem digits_some (w : List Bool) : digits (wd (some w)) = w := by
  rw [wd_some]
  change List.filterMap digit (.L :: (wd w ++ [.L,.R] ++ [.R])) = w
  simp only [List.filterMap_cons, digit, List.filterMap_append, List.filterMap_nil, List.append_nil]
  exact digits_wd w

#print axioms output_within
#print axioms digits_some
end Groundwork.WordOutput
