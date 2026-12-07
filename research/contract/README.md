# Candidate machine acceptance contract

This is a proposed finite-alphabet operational specification for the mathematical target. It is not a theorem or a frozen release contract.

`FrozenContract.lean` defines finite CNF semantics, encodings, a restricted Mathlib FinTM2 program representation, exactness and uniform time. `OrientationFixtures.lean` and `ContractChecks.lean` provide finite checks. The additional target of exactness for general finite CNF is distinct from the subexponential bound for width-at-most-three CNF.

Use Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. This research module requires an independently qualified Mathlib environment; it is not included in the default build. No acceptance or resource theorem has yet been established.

See [UNIFORMIZATION.md](UNIFORMIZATION.md) for open scheduling and cost obligations. The reference count is exponential and is not a permitted implementation fallback.
