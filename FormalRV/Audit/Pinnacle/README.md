# Pinnacle: implementation and verification

**Full-stack implementation milestone completion: 50% (4/8), as of
28 October 2026.** See the [shared completion rubric and remaining milestones](Resource/Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

This audit targets [Webster et al., arXiv:2602.11457v2](https://arxiv.org/abs/2602.11457v2), revised 5 May 2026. It uses the existing FormalRV languages. No new syntax has been introduced.

The installed evidence develops these parts:

- An authored [serial source family](Pinnacle.prog/sources) and its [generated logical stage](Pinnacle.qppm/sources) implement compact workspace reuse, the four per-prime loops, deferred phase corrections, reverse computation and readout. They import shared arithmetic and use an opt-in normalization of existing wire maps. The selected parameter slice, table obligations and unproved semantic connections are recorded in the [Semantic guide](Semantic/README.md). This is not an instantiated RSA-2048 correctness theorem or a reproduction of the paper's optimizing tuple.
- An executable OCaml replay of the paper's resource equations finds a **93,600-qubit, 28.71-day conditional serial witness** at the paper's high-error hardware point. This agrees with the rounded 94-kqubit/month entry, under the explicit interpretations in the report. It does not establish the physical implementation or identify the authors' unpublished optimizing tuple.
- The paper's five [GB codes](Resource/Inputs/README.md) are represented with their actual cyclic stabilizers. Published sparse cyclic seeds are used for distances 6, 10, 16 and 24, with complete logical pairing and orbit checks. The [physical implementation](Resource/QEC/README.md) composes overlapping seeds into signed logical Pauli measurements, checks emitted physical circuits and split recovery, and lowers a grounded data-readout node from the installed logical program. Code distance, noisy decoding and fault-tolerant circuit properties remain explicit assumptions or obligations.
- A [four-lane accumulator regression](../../Examples/Pinnacle/README.md) exercises the reduction and restoration structure with existing arithmetic and syntax. It is a reusable component test, not the optimized paper circuit or its timing.

The whole program is installed at every stage: the [QEC stage](Pinnacle.qec/sources) on the paper's GB254 blocks and the [System listing](Pinnacle.sysprog/sources) at our assumed point ([point](Resource/Inputs/Assumed/README.md)) on the machine of the seven-audit standard ([machine](Resource/Inputs/Standard/README.md)), which the resource VM validates in strict mode (`--require-specs`): 3.69 years (1,346.96 days) per useful sample, peak 83,596 of 84,000 qubits ([runtime guide](Resource/Runtime/README.md)). There is **no full-paper semantic certificate**, the point is ours, five machine capacities are the program's peaks by the standard's rule, and the parallel architecture is open. [System obligations](Resource/System/README.md) identifies these boundaries. A surface-code substitute would not satisfy this audit.

**Stage provenance.** `Pinnacle.sysprog` was compiled on 13-14 November 2026 from the installed `Pinnacle.qec` on the standard machine, by the staged compiler of 79daa05ad that wrote the listing before it ([System report](Resource/Reports/HierarchicalRuntime/Pinnacle.system.json)). `Pinnacle.qppm` and `Pinnacle.qec` were generated at `codex/audit-logical-checkpoint` e6eefd23, whose `Map_inline` renamed every callee binder to a fresh name. After the 2026-10-26 merge with main, `Map_inline` renames a binder only where it would capture (main df208917) and `prepare_mapped_qppm` emits canonical text, so the recorded command now writes a different `.qppm` text; the installed stages, on which the QEC and System rows and the VM verdict rest, are kept as generated. The merge also keeps main's staged compiler (owner decision of 26 October 2026): the listing is compiled by this branch's staged compiler, and two QEC-side behaviours of the branch are now the opt-in passes `site-bounds` and `reset-read-transported` ([ArtifactIdentity.json](Resource/Reports/ArtifactIdentity.json)).

| Evidence | Entry point | What it establishes |
|---|---|---|
| Resource-equation implementation | [Resource guide](Resource/README.md) | Conditional arithmetic, rounding, occupancy and expected-time replay |
| Finite-code declarations | [GB input catalog](Resource/Inputs/README.md) | Code-space representation and logical pairing; not distance or fault tolerance |
| Physical inputs | [Hardware ledger](Resource/Inputs/Hardware/README.md) | Published clocks and footprints, with unspecified services explicit |
| Serial source and reuse | [Semantic guide](Semantic/README.md) | Actual source, generated logical program, complete inner cleanup channel and chronological record ledger under explicit state/layout premises; full traversal and algorithm composition remain open |
| Runtime per stage | [Runtime guide](Resource/Runtime/README.md) | Longest paths of the program, PPM and QEC stages; the System listing's VM verdict; the success hierarchy |
| Current validation | [Validation report](Resource/Reports/Validation.md) | Checks performed and precise full-stack gaps |
| Initial equation report | [First milestone report](Resource/Reports/FirstMilestone.md) | Initial assumptions and discrepancies; current implementation status is above |

The historical overview retained locally predates this work and refers to modules that are no longer present. It is not evidence for the current milestone.

[All audits](../README.md) · [Literature selection](../../../docs/reference/SHOR_AUDIT_LITERATURE_2026-10-17.md)
