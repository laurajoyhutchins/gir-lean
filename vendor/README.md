# Vendored mathematical support

This directory contains the exact transitive source closure of the nine sparsification and machine-resource roots recovered from openai/math at 4eaee87548250b2682affda7d05d947c05554bae. The upstream modules are checked in byte-for-byte except for explicitly recorded import-only patches; they retain their original module names, namespaces, and Apache-2.0 license. See ../LICENSE-APACHE and ../NOTICE.

GIR uses them as a local Lean library, not a Lake dependency on the upstream research repository. GIR-specific ports live in GIR/SAT/Sparsification and GIR/Complexity, not here. SOURCES.json records every original blob, the selected roots, and provenance of the historical DFS adapter. scripts/check_vendor.py verifies the closure and byte identity without networking, including reconstructing the pinned original bytes of every recorded import-only patch. The prior recovery receipt is provenance, not a substitute for qualifying the integrated build.

Do not add unrelated upstream modules. Keep the dependency surface explicit; edit GIR adapters instead of silently modifying vendored proofs. Any deliberate upstream change needs a recorded patch and a new qualification.

The `LeanCompat.lean` patch replaces the root `Mathlib` import with the finite-list, function-update, and natural-log modules. Its six declaration bodies and signatures are unchanged. The original blob remains pinned in `upstream.modules`; `localPatches` records both headers and the patched blob. Kernel qualification is required after this change.
