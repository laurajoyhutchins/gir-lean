# Architecture migration ledger

The canonical root is #134, with the final complexity milestone remaining #8. Do not target the legacy flat-layout snapshot with new work. Qualification is separate from migration; do not mark unverified theorem ports as proved.

| Legacy source | Canonical integration | Disposition |
| --- | --- | --- |
| #8 integrated head 14f928b | #134 | Combined baseline, kernel replay pending |
| #89, #135, #147 | #177 | Storage, terminal splice, runtime arithmetic |
| #162 | #178 | Section 4.6 and uniform counting |
| #171 | #179 | Coarse simulation; shared envelope deduplicated |
| #136, #137, #139 | #180 | Leaf and insertion foundations |
| #142–#176 measured insertion stack (snapshot 2b553e0) | #182 | Remaining 27 measured modules; superseding commits need delta audit |
| #167–#170 | #183 | Retrieval machine |
| #148, #150, #151 | #184 | Occurrence producer and parameter words |
| #175, #181 and later changes | Pending | Migrate unique deltas against the canonical ports |
| #61, #91, #97, #99–#105, #158, #159 | Pending | Compare declarations and recover only missing work |

## Exit criteria

1. Full and focused kernel qualification of #134, then merge to #8.
2. Admission of each canonical proof packet after exact-head replay; resolve shared root imports without duplicate modules.
3. Disposition of every legacy PR and descendant branch, including ongoing commits, with evidence of preservation or explicit documented refusal.
4. All workers use canonical bases; the dependency checker rejects reintroduced flat modules.
5. The final complexity and ETH milestones remain governed by their mathematical acceptance gates.
