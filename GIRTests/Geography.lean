import GIR.Geography.Certification

/-! The concrete construction is available without importing a counting engine. -/
namespace GIRTests

#check GIR.Geography.Address
#check GIR.Geography.Placement
#check GIR.Geography.Incidence
#check GIR.Geography.Prepared
#check GIR.Geography.prepare
#check GIR.Geography.preparedView
#check GIR.Geography.scheduledPrepared
#check GIR.Geography.scheduledPrepared_schemeValid

example : GIR.Geography.mismatches [0, 1, 2] [1, 1, 0] = [1, 0, 1] := by decide

end GIRTests
