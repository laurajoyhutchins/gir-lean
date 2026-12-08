import GIR.Algebra.CoefficientOwner
import GIR.Counting.MaskEnumeration

open GIR.Algebra
open GIR.Counting GIR.RobustRetrieval
example : owner 2 [3,2,0] = some 1 := by decide
example : owner 0 [1,0,0] = some 1 := by decide
example : owner 0 [] = none := by decide
example : boundedWeightMasks 3 1 = [[false,false,false],[false,false,true],[false,true,false],[true,false,false]] := by decide
example : foldMasks (fun w acc => acc + (if weight w = 0 then (-3 : Int) else 2)) 3 1 [] 0 = 3 := by decide
example : boundedWeightMasks 0 0 = [[]] := by decide
example : boundedWeightMasks 2 0 = [[false,false]] := by decide
example : (boundedWeightMasks 2 5).length = 4 := by decide
