# Research specifications

The candidate [machine acceptance contract](contract/README.md) describes an operational target for the exact counting algorithm. It is separate from the default Lean library until its dependencies and mathematical statements are qualified.

Use independent finite experiments in `experiments/` for counterexamples and regression evidence. Experiments do not establish universal correctness or asymptotic bounds.

The recovered counting sparsification and finite-machine mathematics has moved into the normal GIR library (`GIR/SAT/Sparsification`, `GIR/Complexity`, and the local `vendor/OAI` proof support). This directory is for genuinely provisional specifications and experiments, not a second build of established mathematics.
