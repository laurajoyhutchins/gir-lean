import GIR.Counting.PackedContraction

namespace GIRTests.PackedContraction
open GIR.Algebra GIR.Algebra.PackedInteger GIR.Scheme GIR.Counting GIR.RobustRetrieval

/-- Small signed marked schemes exercising local assignments, advice checks,
remote factors, multiple colors, and non-first-axis ownership. The fixture
need not satisfy the separate geographic validity contract. -/
def fixture (seed : Nat) : Scheme Nat (List Int) where
  width := 2
  colors := 2
  variables := [[0,1],[1,0],[0,0]]
  predicates := [[0,1],[1,0]]
  incidences := [0,1,2,3]
  edge := fun i => (i/2,i%3)
  positive := fun i => (seed+i)%2 == 0
  terms := fun i => [⟨i%3, Int.ofNat (1+(seed+i)%3), [i%2,(i+1)%2]⟩,
    ⟨(i+1)%3, -1, [(seed+i)%3, i%2]⟩]
  adviceConstant := fun h i => h.headD 0 + Int.ofNat (i%2)
  domains := [[0,1]]
  unpack := id
  localChecks := fun eta gamma a color x =>
    (seed+eta.length+gamma.length+a+color)%3 != 0 || x (color%3)
  advice := fun _ => [0]

def run : IO Unit := do
  let mut leaves := 0
  let mut nonfirst := 0
  let mut counts := 0
  for seed in List.range 12 do
    let s := fixture seed
    for c in List.range 3 do
      for eta in [[0],[1]] do
        for gamma in [[0],[1]] do
          for a in List.range s.width do
            for m in words s.incidences.length do
              let p := schemeContractPacked s eta gamma a c m
              let q := schemeContract s eta gamma a c m
              if p != q then throw (IO.userError s!"Packed leaf mismatch: {seed} {c} {eta} {gamma} {a} {m}")
              leaves := leaves+1
              if a>0 && p != 0 then nonfirst := nonfirst+1
      let p := countWithSchemePacked s c
      let q := countWithScheme s c
      if p != q then throw (IO.userError s!"Packed count mismatch: {seed} {c}")
      counts := counts+1
  IO.println s!"PASS: {leaves} complete contractions, {counts} complete scheme counts, {nonfirst} nonzero non-first-axis leaves"

end GIRTests.PackedContraction

-- The packed backend shares the same fixed-width semantic product.
#check GIR.Algebra.PackedInteger.packedQuotientMul_fixed
#check GIR.Algebra.ownerEq_iff_projection
