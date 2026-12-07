# Archived parallel research

The following are exact source snapshots outside the default Lake build:

- frozen-contract: upstream PR #538, separate finite-alphabet machine contract and coefficient audit.
- proof-obligations: upstream PR #529, includes intentionally unproved statements.
- shared-integration: upstream PR #532, conditional sparsification adapter with external dependencies.

Each has a source-import manifest. Historical scripts may refer to the original repository layout and are not qualified here. PR #539 is a separate historical qualification branch, not a new mathematical dependency; see https://github.com/laurajoyhutchins/eth-disproof-rust/pull/539.

Review and integrate individual modules only after their dependencies and statements are checked. Do not import drafts into the core merely to satisfy the build.
