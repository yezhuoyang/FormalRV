# Pinnacle: implementation and verification

**Full-stack implementation milestone completion: 37.5% (3/8), as of
18 October 2026.** See the [shared completion rubric and remaining milestones](Resource/Reports/Validation.md#completion-percentage).
This is the overall audit status, not this component's proof coverage or a time estimate.

This audit targets [Webster et al., arXiv:2602.11457v2](https://arxiv.org/abs/2602.11457v2), revised 5 May 2026. It uses the existing FormalRV languages. No new syntax has been introduced.

The installed evidence develops these parts:

- An authored [serial source family](Pinnacle.prog/sources) and its [generated logical stage](Pinnacle.qppm/sources) implement compact workspace reuse, the four per-prime loops, deferred phase corrections, reverse computation and readout. They import shared arithmetic and use an opt-in normalization of existing wire maps. The selected parameter slice, table obligations and unproved semantic connections are recorded in the [Semantic guide](Semantic/README.md). This is not an instantiated RSA-2048 correctness theorem or a reproduction of the paper's optimizing tuple.
- An executable OCaml replay of the paper's resource equations finds a **93,600-qubit, 28.71-day conditional serial witness** at the paper's high-error hardware point. This agrees with the rounded 94-kqubit/month entry, under the explicit interpretations in the report. It does not establish the physical implementation or identify the authors' unpublished optimizing tuple.
- The paper's five [GB codes](Resource/Inputs/README.md) are represented with their actual cyclic stabilizers. Published sparse cyclic seeds are used for distances 6, 10, 16 and 24, with complete logical pairing and orbit checks. The [physical implementation](Resource/QEC/README.md) composes overlapping seeds into signed logical Pauli measurements, checks emitted physical circuits and split recovery, and lowers a grounded data-readout node from the installed logical program. Code distance, noisy decoding and fault-tolerant circuit properties remain explicit assumptions or obligations.
- A [four-lane accumulator regression](../../Examples/Pinnacle/README.md) exercises the reduction and restoration structure with existing arithmetic and syntax. It is a reusable component test, not the optimized paper circuit or its timing.

There is **no full-paper semantic certificate, physical `.qec`, `.sysprog`, or resource-VM admission yet**. The serial source and checked QEC components still need to be connected through complete logical-gate extraction and placement, shared magic-engine delivery, maintained memory and a complete machine. The parallel architecture is also open. [System obligations](Resource/System/README.md) identifies these boundaries. A surface-code substitute would not satisfy this audit.

| Evidence | Entry point | What it establishes |
|---|---|---|
| Resource-equation implementation | [Resource guide](Resource/README.md) | Conditional arithmetic, rounding, occupancy and expected-time replay |
| Finite-code declarations | [GB input catalog](Resource/Inputs/README.md) | Code-space representation and logical pairing; not distance or fault tolerance |
| Physical inputs | [Hardware ledger](Resource/Inputs/Hardware/README.md) | Published clocks and footprints, with unspecified services explicit |
| Serial source and reuse | [Semantic guide](Semantic/README.md) | Actual source, generated logical program, complete inner cleanup channel and chronological record ledger under explicit state/layout premises; full traversal and algorithm composition remain open |
| Current validation | [Validation report](Resource/Reports/Validation.md) | Checks performed and precise full-stack gaps |
| Initial equation report | [First milestone report](Resource/Reports/FirstMilestone.md) | Initial assumptions and discrepancies; current implementation status is above |

The historical overview retained locally predates this work and refers to modules that are no longer present. It is not evidence for the current milestone.

[All audits](../README.md) · [Literature selection](../../../docs/reference/SHOR_AUDIT_LITERATURE_2026-10-17.md)
