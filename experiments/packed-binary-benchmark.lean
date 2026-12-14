import GIR.Algebra.PackedBinary
open GIR.Algebra.PackedInteger

/-- Host codec benchmark. Times exclude test-data construction and validation. -/
def main : IO Unit := do
  IO.println "digits,half_bits,trial,old_pack_ns,new_pack_ns,old_unpack_ns,new_unpack_ns"
  for b in [31,127] do
    for n in [256,1024,4096] do
      let H : Int := 2^b
      let ds := (List.range n).map fun i =>
        let d := H/2 + (Int.ofNat ((i*7919+13)%65521))
        if i%2=0 then d else -d
      for t in List.range 2 do
        let t0 ← IO.monoNanosNow
        let p := pack (2*H) ds
        let t1 ← IO.monoNanosNow
        let q := binaryPack (b+1) ds
        let t2 ← IO.monoNanosNow
        let x := unpack H n p
        let t3 ← IO.monoNanosNow
        let y := binaryUnpack b n q
        let t4 ← IO.monoNanosNow
        if p != q || x != ds || y != ds then throw (IO.userError "benchmark mismatch")
        IO.println s!"{n},{b},{t},{t1-t0},{t2-t1},{t3-t2},{t4-t3}"
