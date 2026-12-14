import GIR.Algebra.PackedScatter

open GIR.Algebra.PackedInteger
namespace GIRTests.PackedScatter

def run : IO Unit := do
  let mut routes := 0
  let mut products := 0
  let mut digits := 0
  for c in List.range 4 do
    for a in List.range 4 do
      let axes := List.replicate a false
      let n := guardCells c a
      let slots := List.replicate n false
      let zeros := List.replicate n (0 : Int)
      for i in List.range (n+8) do
        if route c axes i != guardRankTarget c a i then
          throw (IO.userError s!"route mismatch: {c}, {a}, {i}")
        routes := routes+1
      for t in List.range 8 do
        let xs : List Int := (List.range (min n (t+1))).map (fun i => Int.ofNat ((7*i+t)%11)-5)
        let ys : List Int := (List.range (min n (t+2))).map (fun i => Int.ofNat ((3*i+t)%9)-4)
        let h := 4095
        let B : Int := 2*((h+1 : Nat):Int)
        let got := allocatedGuardProduct c h axes slots xs ys zeros
        let want := (guardFold c a (packedProduct (h+1 : Nat) n (pack B xs) (pack B ys))).toList
        if got != want then throw (IO.userError s!"product mismatch: {c}, {a}, {t}")
        products := products+1
        digits := digits+got.length
  IO.println s!"PASS: {routes} routes, {products} allocated products, {digits} signed digits"

end GIRTests.PackedScatter
