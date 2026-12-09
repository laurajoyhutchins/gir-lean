# Ordered assignment proof qualification

Local extracted proof replay, Lean 4.34.1, compiler 5045d0056413266e57c625dcd7c365b10e377c52. The unchanged source definitions of Mask, words, foldMasks, boundedWeightMasks, MaskCursor, maskStep and MaskWalk and their existing bridge lemmas were assembled under their original namespaces with import Lean. The four new pure lemmas foldl_recordVisit, assignment_visits, maskStep_prefix and maskWalk_prefix passed (exit 0); only propext, Classical.choice, Quot.sound reported. SHA256 of extracted replay source: ff77c396c11e0a70a4fd55f65a371071ceb9ed34d8dc6127f2db4c337100b4a3.

This is not a whole-module replay. The ordered physical traversal and guarded assignment composition require exact-head kernel qualification, and the actual accepted service and admission guard traces remain open. No claim of a closed producer.
