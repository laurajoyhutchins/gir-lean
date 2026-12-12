# Mathematical resource interfaces

The principal statements are expressed through the same operational bounds
previously written out at every level. The shared definitions live in
[GIR/Complexity/Asymptotics/UniformResources.lean](../GIR/Complexity/Asymptotics/UniformResources.lean).

- `UniformSubexponentialResources` selects one constant, polynomial degree
  and integer sublinear exponent before the quantified property.
- `RunsWithin` retains the actual successful run and bounds both its step
  count and every reachable state size.
- `ExactSubexponentialOn` relates a computation to the exact output on a
  specified domain, with the dimension and polynomial base explicit.
  The encoded counter has the same definitionally equal type as before;
  a regression test checks the expansion.
- `SchemeGeometryValid` collects named geometric properties. Its components
  are the same predicates used by `SchemeValid`; signed incidence coverage
  and advice fibres remain separate obligations.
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
