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

## Third packet: cumulative mass and prefix accounting

Exact source blobs from #102 head 3a8b4084d05d89eec3aed6658cf5d4055dad0bf5. Prior local qualification: #99 comments at 3ea13b136121b7f36b4a518fc0c80d25921b0dc8 and 468ddec3f6f4cfd5799bd3921b074ae639b6975c (25 + 17 audits); #101 clean 47-module native replay at d2d6e7011ae9e6eee667d060f09f544ae49d5ea0 and BucketPrefixes replay at 300807f30011e39aca77f273554e3c20fe46766a; #102 native nested collector replay. All were pinned Lean 4.34.1, permitted foundations only. The cumulative mass proof bounds the *physical* coefficient sum before ownership and cancellation, not the net signed answer. The prefix history is proof-only. The current integration reuses exact source blobs and checks that the ten shared native files that differ between #8 and #102 are precisely the coordinated refactors listed below; all other common GIR files match. No vendor changes.

New modules:
- `ClusterMassCore`: `06f5aa5ecf57fb4ab13994aa01f1c4b500b42777`
- `RetrievalMagnitudeCore`: `42e3c37444157594785f5886a0f7b10378ec9794`
- `AccumulatorMagnitudeCore`: `ff958d8f5a7cbe3ddf1f2a590b4c6e689aa58fae`
- `DecoderAdviceCore`: `44a8e40173b4f1f6b8db9b630fb109f4a528559c`
- `ScheduledPhysicalMass`: `a52a402adf3a228fe3d29d1aca5ccd6851de83b3`
- `NestedMassEnvelope`: `d9df6673be48d1308bad480dc6a89b195b9d978e`
- `PhysicalMassExponent`: `ee66b7edc7e77915b0f472bb98a48c95046955a6`
- `ScheduledBucketEnvelope`: `90635ef9fc47c75be4111344dc6a9859b28f52df`
- `BucketPrefixes`: `2b0c9612e7fba0700c865e327df52e1fda28c0a1`
- `BatchMassEnvelope`: `13949f3d63791f9ad8c93391306b3b5e11f0cf49`

Coordinated existing module replacements:
- `GIR/Algebra/PolynomialMass.lean`: `54fb69cf3378a785d4dbff913c6c1cc99f12378c`
- `GIR/Complexity/EnumerationAccounting.lean`: `91d3523ec9868320f67ce7b7f2f5b7f7a66f8690`
- `GIR/Complexity/ContractionBounds.lean`: `c2bc13434e72051a5d548fce7fc903f814563807`
- `GIR/Complexity/ClusterMass.lean`: `c651366be23a4740708b9dd556443e1721a6fc12`
- `GIR/Complexity/RetrievalMagnitude.lean`: `1ebfaa09d7a54802f45dcc0040e0f86215f24649`
- `GIR/Complexity/AccumulatorMagnitude.lean`: `0bdebc4ad4213841d5a70818502bd416dc549743`
- `GIR/Complexity/AdviceBudget.lean`: `1d3eecfe8f151a7f47b3c9a8daa85b050bf1f1c5`
- `GIR/Complexity/ConcreteMagnitude.lean`: `754adca994d0da196983152ffe9b89fe7659a748`
- `GIR/Complexity/OuterMagnitude.lean`: `1bc4532d7b5c4f9d4957bc7d78b87791833c6601`
- `GIR/Complexity/ScheduledBudgets.lean`: `cb194de8dde88c3d2acad9b9062f37a3e8e62006`

Public declarations moved into native core modules retain their names; compatibility imports retain the prior surface. Three existing core-only changes have exact replay receipts; seven compatibility refactors have not been qualified in the full root. Prior prefix replay used the earlier NestedSignedTotals revision; #102 adds generic collector lemmas and retains the bucket definitions. This packet is a consolidation of previously verified native proof slices, not a fresh exact combined-head replay. The existing #8 CI jobs were still in progress when checked. No signed arithmetic machine, serializer, generator, complete leaf, or uniform runtime theorem is asserted. Do not merge #102 as a whole based on this packet.

## Fourth packet: signed arithmetic and accumulator qualification

The #110 combined focused run (48004108339) failed at ScheduledBudgets:102 because a declaration docstring was left before a #print directive by the decoder extraction. Fixed on #8 at 7c45873b0aa5514a7cc89fdf02bca27b5deb9701 by replacing it with an ordinary comment; no theorem body changed. Prior focused runs 48003029171 and 48003558092 passed.

Proposed integration (not admitted until CI qualification):
- `SignedRefinement`: `b61d018985d8172d0303e271c6b8dfa9ef68d89f`
- `GeographicAccumulator`: `5ef1ed52ab9f4b427dda048519ada38722ad0bc7`
- `AccumulatorExecution`: `45ae02077346cc15ddfdffeb41d461f7da8a1bad`
- `FinalizationBudget`: `78332afb9e4a9af53b31e1036fb47707105b93e9`
- `FinalizerPorts`: `2f4f90bc0e795997e17ed71c3b8ecde7fa4929de`

SignedRefinement from #87: 23 audits, six examples, original proof bodies with focused transparent arithmetic dependency slices; the actual SignedArithmetic and BinaryArithmetic source blobs on #8 match its receipts exactly. GeographicAccumulator and AccumulatorExecution from #101's b80793c9c0939f6d7eb49cdf9db59464bda99b1e: all declarations compiled against full vendored proof bodies using the two previously documented local import-only overlays (LeanCompat, ParameterOrder). Exact vendor tree matches #8; shared native changes since that receipt are the previously consolidated support wrappers and generalized NestedSignedTotals. FinalizationBudget and FinalizerPorts from #99 were checked on unmodified Lean core. The packet includes only these five modules and the root/workflow registrations; no unverified finalizer controller or producer. The current exact combined-head replay is a gate, not an already established result. The accumulator execution theorem applies to preloaded canonical signed buckets and magnitude, not geographic input production or complete DFS.

## Fifth packet: exact scheduled record model and preloaded input

Proposed on #111 for combined qualification; source #102 head 3a8b4084d05d89eec3aed6658cf5d4055dad0bf5. Seven previously checked modules:
- `BatchRecordModel`: `bb504cd0a9cdd97e65a35f56c6dbd574d7769a8b`
- `SchemeBatches`: `8be69afcdf29f369fbcc25d8e88db3799e29ae53`
- `ScheduledBatchMass`: `5131e1b56b38433347b322cff25bb2693e2199d1`
- `BatchVolume`: `f24429f3172734ff13764b33cfeb550f4ef84ea2`
- `ScheduledBatchVolume`: `c5989b6e0bcd782f18b3fdab92ec978fa07d65d3`
- `ScheduledStreamInput`: `6eb17e45cd580a4901aad5634bc30d82c3bacd6c`
- `TermRecords`: `8f7fb96b94c48da74e0ea9b2fc57878cd32d6e77`

Receipts: #102 comment at 1552ee265ecc126ba06baac05e96b3585ef62f54 (exact complete scheduled volume and parser dependency closure, 81/84 modules, local import-only overlays); 183d09484394b76cfa3385bfe910925498be218c (actual structured initial state and trace-resource specialization, nine audits, same overlays). All checked source identities match. Recursive repository tree comparison between repaired #8 at 7c45873b0aa5514a7cc89fdf02bca27b5deb9701 and #102 found no changed common vendor files, and exactly one changed common GIR file (ScheduledBudgets documentation-comment fix). Root and focused targets include the previous arithmetic packet so it is checked together. No semantic slices in these later replay receipts, but the full original legacy imports and combined root still need CI. ScheduledStreamExecution is deliberately excluded: trace existence for the complete consumer remains unqualified. The stream model is preloaded and its length and existing consumer allowance are bounded; this is not a generation-time result. No new runtime algorithm or vendor modifications.

## Sixth packet: concrete preloaded stream consumer

Staged on #113 for qualification only. Source #102 head 3a8b4084d05d89eec3aed6658cf5d4055dad0bf5. Existing #98 receipts document complete per-term, whole-polynomial, batch-stream and canonical output program proofs using complete vendored declarations with local import-only overlays. #102 moved shared record and resource definitions into BatchRecordModel without intended changes to their semantics; TermMachine, PolynomialMachine, ContractionBatch and ContractionStream have changed source blobs and their post-extraction proof closure requires replay. ScheduledStreamExecution is an existing candidate, never previously qualified; do not count it as checked. The remaining sources match the #98 receipts, subject to exact-import and combined-head replay.

- `OwnerRecords`: `f7b3b8845a9b5293e0b42a7e6cc77b3ad6cd5692`
- `TermFoldBridge`: `002865466bdc813d3ac6f2f9d522da524644276a`
- `TermIteration`: `9cbf0d936f52c72f4c7dab6ebf4987d3bf9f984f`
- `TermHeaderMachine`: `59c968fee0d4062fb9668ba6a4f9249ad1aa6ad5`
- `TermContributionMachine`: `95b889f196246c48731c73c63a1b6770ab484ac4`
- `OwnerCursorMachine`: `4cf1da07c0ecc4a16521991c16ac26ace428ba9c`
- `TermMachine`: `a04f12425889b0e94283c0939139230f6ed09d7f`
- `PolynomialMachine`: `140c074e24a7a635c68238fc799d9ce79472a2ae`
- `ContractionBatch`: `ad966c68f383ed2f24c0ce58dca80e5203d5c466`
- `ContractionStream`: `499fb679dd9b82f8bf430903f4757ce25c39893e`
- `ScheduledStreamExecution`: `82afc3d3992cbe2a4cbe44a9ff72ae7f876ae24d`
- `CountOutputMachine`: `21e7feebd49699f73ca7f8b765a05850b8a18eea`
- `CountOutputTape`: `9d8a8960b6143af3c309e5a5c51ce11613ef4c23`

Gate: focused build of ScheduledStreamExecution and CountOutputTape (including recursive concrete machine closure), plus preceding arithmetic targets. Repair any failures before merging; no new proof-body implementation in this packet. The contract is for preloaded actual scheduled serialized input. Even successful qualification does not establish the measured production of those records, occurrence header production, final DFS composition or uniform end-to-end bit runtime. CountOutputMachine requires global nonnegativity; no per-contraction unsigned finalization. No vendor edits.

#114 repaired exact focused CI passed (48008120886); merged into #8 at 1913d53389cb8c50bfcf4288574647fdbac1c48c. Full-root replay remains pending.

## Production packet

Four existing modules staged independently of the pending stream consumer (#114). FactorCheckReceipts passed exact focused CI on #94 (47948482211); ProducerFramingBudget and ProducerFrameMachine passed #106 focused CI (48000403079). InsertionKeyMachine was repaired on #107 (9ce16ca31c9f27ce32000b6b07edf5072745b1e2) by explicit equality cases instead of rewriting under a dependent Decidable instance. This changes no theorem statements or executable definitions. The repaired module is not yet qualified. Admission requires exact combined focused replay. Input framing adapters require preconstructed words; decoder receipts count source-level structural operations, not complete bit-machine production.

- `FactorCheckReceipts`: `fcfeeee47e79eb547c5741493bee67361efe80be`
- `ProducerFramingBudget`: `c3d37f04d9b811481464b61366ceec356037ad59`
- `ProducerFrameMachine`: `ece9c52b6b0c39572633153ab497b4e30d1c9dfa`
- `InsertionKeyMachine`: `bb3c73974fd4ecea1289517a7c597a60b1eecee0`

Synchronized #117 with the admitted #114 consumer; retained both import lists and verification targets. All four producer blobs unchanged. Combined focused gate includes the scheduled stream execution and canonical output tape.

## Uniform rate and occurrence multiplicity packet

After #121 full qualification (48084008034) and admission at a22509d72165f1574d1af584616069a3b4a855ae, consolidate exact source blobs from #123/#131 and #125. #123 full replay 48084594068 and focused 48084594202 passed. #131 focused 48088483019 passed; full replay pending at staging. #125 full replay 48084822580 and focused 48084822721 passed. Exact recursive tree comparison found no changed common native or vendor source files. Combined qualification is required before admission.

- `GIR/Complexity/UniformBatchRate.lean`: `0257a7c9cfb74050e6c0afa975222fd6aadd859f`
- `GIR/Complexity/UniformTerminalDensity.lean`: `f4e8250abcf8f06fc2b2bf6537b966437ccc1d88`
- `GIR/Complexity/MultiplicityWord.lean`: `67080b6f6f33595f367d71fcb9c84c893514e53b`
- `GIR/Complexity/MultiplicityMachine.lean`: `13d885e581ef4d862791dd45186e37ff8b4e9ec0`
- `GIR/Complexity/MultiplicityCompiled.lean`: `2c2b100ec80f855eb35bdaf9cdc5296daf2c78cb`
- `GIR/Complexity/UnusedHeaderMachine.lean`: `ca0a32feb68c23bb3db0ea879866ac0195b22e3c`
- `GIR/Complexity/UnusedHeaderBoundary.lean`: `410cf7df3a60e8e035f2369535222964a9855e83`
- `GIR/Complexity/MultiplicityBoundary.lean`: `1680a49dc1bf00e9f78aca083a9d3864fe92ced5`

Density is discharged for admitted terminal formulas, not a raw DFS admission or producer cost theorem. Multiplicity commands consume loaded headers and words.

## Synchronized candidate #118

Exact module blobs from bd9cdca71b6802a5ee79353dddd150cdfd092f0b on f039648406850b1e2e4c6a33deeafb416090e445. No changed common native or vendor source. Previous repair had no PR workflow on stale base. Qualification remains required.

- `GIR/Complexity/ClauseReceipts.lean`: `e4af22bae82258b5576d85c8df6e98901c5d454d`
- `GIR/Complexity/PreparedClusterProduction.lean`: `41c84fa33e124cf2a5f6d98d3767bcf583b3a74c`
- `GIR/Complexity/PreparedFactorBounds.lean`: `225da0025bf6249ec3b4f310962a05a2285b0752`
- `GIR/Complexity/ScheduledClusterProduction.lean`: `820c7cd8e855d9bb04c38b5df08cef50b668c062`
- `GIR/Complexity/ScheduledClusterEnvelope.lean`: `b5182d7dcb2065dc3b4185e5392ad4fd42c73d3a`
- `GIR/Complexity/PreparedContractProduction.lean`: `b11fb274e01e6d2b4269cab5d24202dab121cb2a`
- `GIR/Complexity/PreparedBatchProduction.lean`: `981d7dab00d5382553b627f00f223836257219c5`

## Unified preloaded leaf and signed coefficient arithmetic

After #133 full qualification (48090670407) and admission at f039648406850b1e2e4c6a33deeafb416090e445, consolidate exact source blobs from #130 (full 48090438841, focused 48090438808) and #132 (full 48092648862, focused 48092648858). Both passed. Recursive exact tree comparison found no changed common native or vendor source files. Combined qualification is required before admission.

- `GIR/Complexity/PreloadedOccurrenceLeaf.lean`: `c3dd4fb5bf8159e16f617075f3ced99af893c312`
- `GIR/Complexity/ProducerCoefficientMachine.lean`: `64f0428568d1a854703a6ce4bc4b1d4c877aca50`
- `GIR/Complexity/ProducerCoefficientAddition.lean`: `111b87949bc3df4e5d3d5db7c9a3c718211c3440`
- `GIR/Complexity/ProducerCoefficientCanonical.lean`: `f8f42476dc148b8156c5120ddb99585b700ff930`

The leaf consumes preloaded scheduled records and headers; arithmetic callbacks consume preloaded operands. Raw-input preparation and measured producer traversal remain open.

Reconciled with #8 at 6f5cb601c0b0053b066e6497cd21b26c26647e56; the four source blobs remain exact. Combined qualification is required on this integration head.
