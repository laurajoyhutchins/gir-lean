# Finite experiments

These independent Python oracles investigate mathematical identities and detect implementation errors on bounded inputs. They are not universal proofs, kernel replays, or evidence of an asymptotic bound. No canonical Lean module depends on them.

| Experiment | Scope | Reproduce from the repository root |
| --- | --- | --- |
| Marked clause expansion | Signed branch expansion, including empty clauses and cancellations | `python3 experiments/marked_clause_expansion.py` |
| Whole-input expansion | Selection, clustering, repeated incidences and empty inputs | `python3 experiments/whole_input_expansion.py` |
| Coefficient audit | Signed retrieval, truncation, first-eligible ownership and mutation checks | See [coefficient audit](coefficient-audit/README.md) |

All current experiments use the Python standard library. Keep exact-integer polynomial helpers in `polynomial.py`; coefficient-specific operations are in `coefficient-audit/primitives.py`. Fixed seeds are documented in the executable sources. Write generated results outside the source tree, record the source revision and parameters, and distinguish historical receipts from new runs.

Promote stable counterexamples to maintained regression tests. Promote universal results only through qualified Lean proofs. Avoid adding new version-numbered implementations or directories without an independent mathematical purpose.
