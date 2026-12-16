import GIRCSLib.Input

namespace GIR.CSLibBridge

-- Numeric labels are irrelevant to the ambient variable count.
example : wire [[(1000000,true)]] =
    [true,false,true,false,true,false,false,true] := by decide

-- Preserve multiplicity, signs, and the empty-clause convention.
example : wire [[(42,true)],[(42,false)]] =
    [true,false,true,true,false,true,false,false,true,true,false,false,false] := by decide

example : wire [] = [false,false] := by decide
example : wire [[]] = [false,true,false,false] := by decide

-- Width four is rejected before running the GIR counter.
example : guardedRaw [[(42,true),(42,true),(42,true),(42,true)]] = [[]] := by decide

end GIR.CSLibBridge
