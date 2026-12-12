# Vendored mathematical support

The active OpenAI source closure contains mathematical CNF semantics, normalization, deterministic serialization, disjoint sparsification, visit bounds, and combinatorial visit bounds. The actual GIR executable uses the separate typed PolyT compiler. The historical hand-written bit/register/stack machine implementation is not a root of the retained OAI library.

The source pin is openai/math at 4eaee87548250b2682affda7d05d947c05554bae (Apache-2.0). The modules retain their upstream names and all retained declaration bodies and types are unchanged. The manifest records original hashes, active roots, the former nine roots, exact source extractions, import-only patches, and the last active blob of every pruned source. The retired extraction records identify the immutable pre-pruning commit rather than retaining redundant archived machine source in the active tree. The original serializer remains a non-Lean provenance witness for its exact mathematical excerpt. The retired encoding-bound excerpt is recoverable at its recorded pre-pruning commit. See ../LICENSE-APACHE and ../NOTICE.

`scripts/check_vendor.py` verifies the active import closure, the exact reconstruction of extracted sources from pinned original bytes, and every surviving local direct vendor import. A successful source audit is not a Lean kernel qualification. Full fresh replay and axiom qualification are required after pruning.

Do not reintroduce historical machine roots to recover a mathematical lemma: extract that lemma with its precise mathematical dependencies and provenance instead.
