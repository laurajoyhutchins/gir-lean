# Consolidated producer dimensions

Stacked on #273, source revision `9b52b335f9f20de7b09bc77187cd9560b278fc9d`. No changes to the
canonical executable, the final acceptance theorem, the schedule, or #276's
geographic slack/physical resource changes.

The previous `producerDimension` included `Section46.totalOverhead`, a
structural receipt bound for the older producer. The PolyT scheduled product
prefix proof only needs a common majorant of the actual key rectangle,
coefficient bit lengths, factor counts and numeric dimensions. Replace the
receipt overhead by the direct envelope

    (producerDegree r N f + 1)^(2 * universalK (4*r))
      + 2000*(N+f.length+universalK (4*r)+r+2)^5.

One shared degree inequality proves both the finite producer certificate and
the uniform rectangle bound. The latter uses the existing sublinear growth
lemma with exponent proportional to scheduleScale(n)^15 * (log2(n+2)+1),
rather than the older total-overhead exponent involving power 35. The
existing public statements of `producer_dimensions` and
`uniform_producerDimension` are preserved. Their common envelope now has a
different, directly mathematical definition.

Move the shared terminal-size polynomial lemma into its own mathematical
module, preserving its declaration name; import it directly from both
consumers. The old reference accounting module explicitly imports its own
dependencies. No compatibility theorem or duplicate lemma is introduced.

The old Section 4.6 structural-visit proof is retained for its independent
reference certificate; it is no longer an import prerequisite of the
producer resource module. This is a candidate source change, not a claim
that the acceptance exponent is improved: that requires tracing actual
final-theorem dependencies and qualifying the full proof. Pending parent and
focused Lean qualification.
