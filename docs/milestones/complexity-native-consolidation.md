# Native complexity consolidation

This packet incorporates exact previously checked source blobs, not the unqualified machine adapters in their parent PRs. PR #84 (UniformGrowth) was merged separately at 4348667150484a5523b23c404a3244fadb7ec4c2.

| Module | Source PR | Git blob |
|---|---|---|
| StorageAccounting | #89 | `148b63c0ee75920a4fb42b3a3e2ff5096c356326` |
| SignedTotals | #96 | `57ed1db8a61b0fab39d56fec051e1eb7c94dfa97` |
| OwnerScan | #98 | `8601b93f85d6f57f581314a85e5bd70e890f9110` |
| OwnedScanFold | #98 | `418ce41c5f826b9cdbdf97854d1efae00e8fa5dd` |
| PreparedIncidenceSizes | #103 | `d08053f334dc15ab3a8ecd481c7385ac66973348` |
| ScheduledIncidenceBounds | #103 | `9fd62f5616803673865a34f3b200de2d7febf8cf` |
| TraversalProjection | #105 | `b1511e635d56cc48a9b1f3e15e89aa431d86e006` |
| InsertionCursor | #107 | `afb444038433639890debe46f294a0d23b22d14b` |

Qualification: focused local Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52) receipts recorded in the respective PRs. All 39 native dependency source paths in the restored #70 import closure (374dd791e26aa139534e8a57f57f7dbf6483b0ed) match the milestone baseline (35fd85aff173f083a6dd8daecef762ff6ce91694) by Git blob identity; new modules have exact checked blob identities. UniformGrowth imports Lean only. SignedTotals and OwnerScan/OwnedScanFold depend on the existing Polynomial module and one another; the scheduled incidence bounds depend on the checked PreparedIncidenceSizes module and native geography certification. Root and focused workflow coverage added. No new vendor dependency, proof axiom, or changes to existing mathematical definitions. This is **focused qualification**, not an exact combined full-root kernel replay. The existing milestone and parent PRs remain subject to combined qualification; no machine realization or uniform runtime result is asserted. Do not import unverified siblings by ancestry.

## Second packet: physical support and batch accounting

Source: #102 head `3a8b4084d05d89eec3aed6658cf5d4055dad0bf5`. Exact core-only receipts in #102 comments at `fc69d15272e9b4a460edd676c9b2953789f1c32b`, `75a85a378147734b6c3a8803aa05d992f816cd91`, and the #101/#102 nested counting replay. Six checked native modules:

- `GIR/Algebra/PolynomialSupportCore.lean`: `8a21e9be117713569644d535affc6cdbbc0005f8`
- `GIR/Complexity/DegreeAccountingCore.lean`: `699740c22283aeb872831c8f5c538dc7fec4a6f0`
- `GIR/Complexity/ScheduledSupport.lean`: `da3c22a6781bb65b23278d2207de3bb68ce0bd9d`
- `GIR/Complexity/NestedSignedTotals.lean`: `77e8f18516e082cb1a5b79edeefc7650bf90b3b1`
- `GIR/Complexity/BatchTraversal.lean`: `cca4447f94cd0b1de48209401aed23ea3a0a7224`
- `GIR/Complexity/BatchVolumeArithmetic.lean`: `04d1ddc7539a5e3105760766207492a407c5a8bd`

The existing PolynomialSupport and DegreeAccounting modules are replaced with the exact #102 compatibility wrappers (respectively blobs `6c7cf061389d4ccdcc0a38dbcafecf9a92f791d3` and `fd55d2fd5793903e4eda5475b4341ee06f63dda9`). The retained Finset proof bodies in PolynomialSupport are byte-for-byte identical after excluding axiom print directives; DegreeAccounting is an import-only wrapper. All public names are retained. These two wrappers and full combined root have not been independently kernel-replayed. The underlying support core, degree core and ScheduledSupport were checked without Mathlib or slices (18 explicit audits); BatchTraversal and BatchVolumeArithmetic are separately checked native modules; NestedSignedTotals was replayed on #102. No changes to vendor or runtime definitions. The cumulative mass path requires further coordinated compatibility refactors; it and the machine closure are deliberately excluded. Do not mistake the numerical volume and callback bounds for actual generation or execution.
