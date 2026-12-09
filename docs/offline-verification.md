# Offline milestone proof bundles

The compiler-only profiles (CNF, algebra, abstract counting, exact leaf) need no Mathlib. The finite-search and section46 profiles require the corresponding complexity modules to exist in the selected checkout. For a proof worker, a bundle is a source closure plus trusted external compiled objects, not a native binary or complete Lake environment.

## Create a bundle

From a clean checkout, with the pinned Linux Lean 4.34.1 compiler installed:

    python3 scripts/offline_milestone.py pack --repo . --lean lean \
      --profile cnf --revision "$(git rev-parse HEAD)" --output /tmp/cnf-bundle

Use --plan-only instead of --output to inspect the actual Lean-resolved dependency graph before restoring external objects. --entry can be repeated to select particular local modules. For a Mathlib-dependent profile, populate the package source checkouts at the lake-manifest.json pins and supply the selected trusted compiled objects in their .lake/build/lib/lean directories, or use --package NAME=SOURCE_CHECKOUT and --objects NAME=COMPILED_OBJECT_ROOT. A missing object fails the pack. The packer does not download or build external dependencies.

## Replay

    python3 /tmp/cnf-bundle/offline_milestone.py replay \
      --bundle /tmp/cnf-bundle --lean lean

The bundle checks its complete file inventory and SHA-256 digests, sets a fresh LEAN_PATH, compiles each local module once in topological order using one worker, and invokes the repository's transitive axiom audit. A replay does not use Lake, need a Git checkout, or require network access. Output objects are temporary and never written into the shared proof runtime. The compiler must be restored separately; use the repository-pinned release archive and verify its digest.

## Qualification boundary

The manifest authenticates selected object bytes relative to that manifest; it is not a signature or independent proof of external cache provenance. Supply an already qualified dependency cache. For a caller-supplied source archive, the commit identity is supplied by the caller; for a Git checkout, the packer checks HEAD and tracked file cleanliness. This is not a security sandbox for arbitrary Lean code, a replacement for full Lake qualification, or a guarantee of native-code, editor, or dynamic plugin support. The source-only bundle and replay path have been exercised on the archived complexity snapshot 0e04d529c000a7d180c6913fea4ce17cf6ba35fc. CNF, algebra, abstract counting, exact leaf, and finite search (92 Mathlib and 33 supporting-package modules) passed direct replay. Full sparsification and section 4.6 packaging and replay are not yet qualified. Rebuild per revision as the proof graph changes.
