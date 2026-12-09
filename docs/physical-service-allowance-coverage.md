# Physical service allowance coverage

This is a candidate common numerical allowance, not an execution certificate.

Existing source bounds at convergence snapshot af811e8:
- FactorListFold.foldBudget_polynomial: (17025+30000*31^5)*(M+3)^11.
- SignedClusterHandoff.resourceAllowance: (8000+11000*31^4)*(M+3)^8.
- FactorListFold.archiveAllowance_polynomial: 1000*(M+3)^5.
- ScheduledClusterStep.allowance: fold + 6*archive + 8 + signed.
- Row reset: 104*A+165 including lift, provided all 52 old stack lengths <= A.
- Product unit: 49*W+70 including lift.
- Reload: 2*old+7*source+8 <= 9*A+8.
- Factor append: 8*payload+11 including lift.
- Archive restoration: 10*archive+3 including lift.
- PhysicalRetrievalFactor.command_eval: 2700*(s.length+2)^3+9*bs.length+8*payload.length+23, plus one lift.
- Framing reserve: 20*A+10*(R+1)+16 is a numerical placeholder to be linked to actual per-batch traces, not a qualified framing theorem.

All these inequalities require live dimensions or word-length bounds. In particular the accumulated stream can exceed a per-polynomial archive bound: its actual restoration must be charged separately to the consumer input-volume allowance. The allowances for 16 copies/appends/restorations are a fixed numerical reserve, NOT a proved count of service invocations in a concrete stage. This covers one arithmetic fold and signed handoff and bounded lifecycle work; it does not yet dominate arbitrary Services, physical cluster preparation, predicate/admission, database selection, canonical retrieval merge, advice constants, or complete factor generation. No unconditional fixed K,p for the full machine is asserted. The final stage contracts must prove actual local aggregate work <= this allowance or enlarge it by another fixed polynomial.

Qualification: independent core Nat proof candidate, full replay pending.
