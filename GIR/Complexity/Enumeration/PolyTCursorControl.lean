import GIR.Complexity.Enumeration.PolyTCursorBridge
import ToTuring.Poly.IsPoly
import ToTuring.Lib.List3

/-! Compile the existing pure control transitions, without linking the legacy
physical ports or introducing another enumeration order. -/
namespace GIR.Complexity.ProducerControl
open Groundwork
set_option maxHeartbeats 500000

def maskNext (c : MaskControl) : MaskControl :=
  let n := c.1
  let cap := c.2.1
  let path := c.2.2.1
  let down := c.2.2.2.1
  let live := c.2.2.2.2
  if down then
    if n == 0 then (n,cap,path,false,live)
    else (n-1,cap,false::path,down,live)
  else if path.isEmpty then (n,cap,path,down,false)
  else if path.headD false then (n+1,cap+1,path.tail,down,live)
  else if cap == 0 then (n+1,cap,path.tail,down,live)
  else (n,cap-1,true::path.tail,true,live)

theorem maskNext_eq (c : MaskControl) : maskNext c = maskControlNext c := by
  rcases c with ⟨n,cap,path,down,live⟩
  cases down <;> cases n <;> cases cap <;> cases path with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem maskControlNext_poly : PolyT maskControlNext := by
  have h : PolyT maskNext := by unfold maskNext; dsimp only; fun_prop
  exact h.congr maskNext_eq

def choiceNext (c : ChoiceControl) : ChoiceControl :=
  let rem := c.1
  let budget := c.2.1
  let digits := c.2.2.1
  let down := c.2.2.2.1
  let live := c.2.2.2.2
  if down then
    if rem.isEmpty || rem.headD 0 == 0 then (rem,budget,digits,false,live)
    else (rem.tail,(rem.headD 0-1)::budget,0::digits,down,live)
  else if budget.isEmpty || digits.isEmpty then (rem,budget,digits,down,false)
  else if budget.headD 0 == 0 then ((digits.headD 0+1)::rem,budget.tail,digits.tail,down,live)
  else (rem,(budget.headD 0-1)::budget.tail,(digits.headD 0+1)::digits.tail,true,live)

theorem choiceNext_eq (c : ChoiceControl) : choiceNext c = choiceControlNext c := by
  rcases c with ⟨rem,budget,digits,down,live⟩
  cases down with
  | true => cases rem with
    | nil => rfl
    | cons m ms => cases m <;> rfl
  | false => cases budget with
    | nil => rfl
    | cons m ms => cases digits with
      | nil => cases m <;> rfl
      | cons d ds => cases m <;> rfl

theorem choiceControlNext_poly : PolyT choiceControlNext := by
  have h : PolyT choiceNext := by unfold choiceNext; dsimp only; fun_prop
  exact h.congr choiceNext_eq

#print axioms maskNext_eq
#print axioms maskControlNext_poly
#print axioms choiceNext_eq
#print axioms choiceControlNext_poly
end GIR.Complexity.ProducerControl
