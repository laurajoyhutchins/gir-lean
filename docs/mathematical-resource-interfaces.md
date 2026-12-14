# Mathematical resource interfaces

The principal statements are expressed through the same operational bounds
previously written out at every level. The shared definitions live in
[GIR/Complexity/Asymptotics/UniformResources.lean](../GIR/Complexity/Asymptotics/UniformResources.lean).

- `UniformSubexponentialResources` selects one constant, polynomial degree
  and integer sublinear exponent before the quantified property.
- `RunsWithinTimeSpace` retains one successful run with independent bounds
  on its step count and every reachable state size. `RunsWithin` is the
  equal-allowance specialization; both uniform exactness interfaces use
  the same operational certificate.
- `ExactSubexponentialOn` relates a computation to the exact output on a
  specified domain, with the dimension and polynomial base explicit.
  The encoded counter has the same definitionally equal type as before;
  a regression test checks the expansion.
- `SchemeValid` extends `SchemeGeometryValid` for the identical scheme,
  variable count, cap and formula. Signed incidence coverage and advice
  fibres remain separate obligations, with no copied geometry fields.
- `GeographicAdmission` certifies the placement, balance and global-budget
  gates for one placement. `PreparedAdmission` extends it with the support
  gate on the actual preparation of that placement. The direct branch
  continues to use its own proof of support, not the large-branch gates.
- `PolynomialEnvelope` in `GIR/Complexity/Asymptotics/PolynomialEnvelope.lean` is the shared coefficient/degree
  representation and evaluator for delayed `PBWitness` parameters,
  compiler time/output monomials, and uniform subexponential resource
  contracts. The polynomial base is explicit, and exponent proofs remain
  separate from numerical data. All former bound expressions are
  definitionally equal to their replacements.
- `SteppedWitness` owns the common state encoding, carried-state
  proof and initialization, transition and output certificates.
  `IsPolyTWitness` and `NumberedStepped` specialize the same witness
  family interface. The numbered-to-ordinary projection retains the
  exact existing fragment and resource witnesses by definitional equality.
- Original and reduced dimensions, formula and pending frontier have named
  views of the same compiler-supported tuples. Their runtime encodings
  and compiler certificates are not changed.

The frozen external contract, machine witness, reference counts, proof
dependencies and historical qualification receipts are not weakened or
replaced. This is a candidate refactor; qualification must establish that
the existing proofs and consumers still elaborate.

The geographic leaf now uses the same exact-subexponential interface as
the encoded counter, with the named admitted-terminal domain and original
model count. The actual leaf, prepared counter, and sparsified counter
are named `geographicLeaf`, `preparedCounter`, and `sparsifiedCounter`.
Their computation and compiler certificates are unchanged apart from names.

## Reusing machine witnesses during elaboration

`numbered_fun` composes certified closures over elaborated expressions.
It indexes the imported and current declaration environment once per
invocation, selecting public safe data-valued definitions with a named function in the
result of their `PolyTWitness` type, including parameterized ones. No attribute
registration or witness naming convention is needed. Private, partial,
unsafe, axiomatic and explicitly noncomputable declarations are excluded
from automatic global discovery. Local witnesses take precedence.

For an application `f (g x)`, the tactic reuses an exact certificate for
`f` and recursively synthesizes the certificate for `g` before attempting
to unfold `f`. Global matching uses eta-contracted function expressions and
checks the full witness type, including the encodings. Lean's unifier
instantiates type, universe and ordinary function parameters; typeclass
synthesis discharges remaining instance parameters. Unresolved data, proof
or universe arguments reject a candidate, and candidate metavariables are
isolated. Multiple candidates
must be definitionally equal as data; otherwise the caller must explicitly
select a local certificate. No new representation or propositional witness
is introduced.

The eta/gamma data compilers are initial migration examples. Their
regressions compare the generated data-valued witnesses with the
previous explicit compositions, not merely the resulting propositions.
The index's full-environment scan cost has not yet been measured on GIR.
For `List.foldl` and `List.foldr`, the tactic synthesizes the list, initial
state, and paired callback witnesses, then matches a local `PolyTWitness.Bound`
against the existing prefix/suffix or additive growth rule. A missing or
ambiguous bound fails explicitly; no numerical bound or proof is guessed.
`linearData_numbered` is the first migrated fold: it retains its original
polynomial and growth proof, with the machine assembled by `numbered_fun`.
General recursion and automatic derivation of new growth inequalities still
require further certified rules. Certificates with uninferrable non-instance
arguments require explicit selection. The tactic is not Lean's native
executable compiler and does not infer arbitrary time or space bounds.


### Stepped-machine synthesis

For a concrete machine `M : Stepped α β`, the `derive_machine` tactic
constructs an `IsPolyTWitness M` by resolving the encoding and carried-state
instance for its actual state and size measure, then invoking the same
function synthesizer for initialization, transition, and output. It exposes
the operation projections without eagerly unfolding named functions, so
existing certificates are reused. Structure updates can retain operations
from earlier machine definitions. Independent sum branches use the existing
`sumCore` rule; branches capturing the outer input still need a separate
certified construction.

The preparation machine is the first migrated stepped witness. Its
regressions require definitional equality with the three previous explicit
operation certificates. Missing encodings, carried-state instances, or
unsupported operation certificates are not replaced with assumptions.
This does not infer a bound on the number of machine steps or reachable
state sizes. The current tactic runs the function discovery pass for each
of the three fields; sharing that pass and qualifying the actual GIR
regressions remain follow-up work.
