import GIR.Geography.Certification
import GIR.Counting.ModelCountEquality
import GIR.SAT.OccurrenceMultiplicity

/-! Focused executable differential checks through the canonical scheme counter. -/
open GIR.Counting GIR.Geography GIR.SAT.Occurrence

def samples : List (Nat × GIR.CNF.Formula) :=
  [(0,[]),(0,[[]]),(4,[]),(4,[[(1,true),(3,false)]]),
    (2,[[(0,true),(1,true)]]),(2,[[(0,true)],[(1,false)]]),
    (2,[[(0,true),(1,true)],[(0,false),(1,false)]]),
    (1,[[(0,true)],[(0,false)]])]

def runChecks : IO Unit := do
  for (n,f) in samples do
    let want := GIR.CNF.modelCount n f
    let cap := (f.flatten.length+1)/2
    let rows := f.map (List.map Prod.fst)
    let p := place 2 1 n rows
    let q := prepare p 0 f
    unless validGraph n rows && placementOK n rows p && balanceOK n rows p && supportOK q cap do
      throw (IO.userError "geographic fixture failed admission")
    let got := countWithScheme (preparedView q) cap
    if got != (want : Int) then throw (IO.userError s!"{n} {repr f}: {got} != {want}")
  IO.println s!"{samples.length} bounded-degree differential cases passed"
  let f : GIR.CNF.Formula := [[(0,true),(1,true)],[(0,false)]]
  let r := reduce 4 f
  if !validGraph r.n (r.formula.map (List.map Prod.fst)) then
    throw (IO.userError "invalid reduced graph")
  let q := prepare (place 2 1 r.n (r.formula.map (List.map Prod.fst))) 0 r.formula
  if 2^r.unused * (countWithScheme (preparedView q) 2).toNat != GIR.CNF.modelCount 4 f then
    throw (IO.userError "reduction failed")
  IO.println "occurrence reduction and unused-variable multiplier passed"
  -- This hand-placed copy exercises an actual nonzero geographically
  -- remote coefficient; the small k=1 complement-only fixture cannot.
  let s := [false,false,true,true]
  let t := [false,true,false,true]
  let labels : Pair := ([0,0,0,0],[1,1,1,1])
  let x := swap s labels.1 labels.2
  let y := swap t labels.1 labels.2
  let p : Placement := ⟨2,2,[x.1,y.1],[x.2,y.2],
    [⟨(0,0),0,labels,s⟩,⟨(1,1),0,labels,t⟩]⟩
  let f : GIR.CNF.Formula := [[(0,true)],[(1,false)]]
  let q := prepare p 0 f
  if !placementOK 2 [[0],[1]] p || !supportOK q 1 then
    throw (IO.userError "remote fixture failed admission")
  if !(q.incidences.any fun i => i.terms.any fun t => t.degree.sum > 0) then
    throw (IO.userError "remote decoder branch was not exercised")
  if countWithScheme (preparedView q) 1 != (GIR.CNF.modelCount 2 f : Int) then
    throw (IO.userError "remote fixture count failed")
  IO.println "nonzero remote coefficient and restricted marker ownership passed"
  if validGraph 1 [[1]] then throw (IO.userError "bad index accepted")

#eval runChecks
