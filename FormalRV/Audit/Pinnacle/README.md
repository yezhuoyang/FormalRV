# Pinnacle: implementation and audit started

This audit targets [Webster et al., arXiv:2602.11457v2](https://arxiv.org/abs/2602.11457v2), revised 5 May 2026. It uses the existing FormalRV languages. No new syntax or compiler rule has been introduced.

The first milestone has three parts:

- An executable OCaml replay of the paper's resource equations finds a **93,600-qubit, 28.71-day conditional serial witness** at the paper's high-error hardware point. This agrees with the rounded 94-kqubit/month entry, under the explicit interpretations in the report. It does not establish the physical implementation or identify the authors' unpublished optimizing tuple.
- The paper's five [GB codes](Resource/Inputs/README.md) are represented with their actual cyclic stabilizers in the existing finite-code declarations. Algebraic logical bases are supplied for validation; they are not the paper's sparse gadget basis, and code distance remains a stated parameter.
- A [four-lane accumulator regression](../../Examples/Pinnacle/README.md) exercises the reduction and restoration structure with existing arithmetic and syntax. It is a reusable component test, not the optimized paper circuit or its timing.

There is **no full Pinnacle `.prog`, physical `.qec`, `.sysprog`, or resource-VM admission yet**. In particular, the actual GB-code logical-measurement gadgets, bridges, magic engine, memory access and parallel schedule remain to be constructed and checked. A surface-code substitute would not satisfy this audit.

| Evidence | Entry point | What it establishes |
|---|---|---|
| Resource-equation implementation | [Resource guide](Resource/README.md) | Conditional arithmetic, rounding, occupancy and expected-time replay |
| Finite-code declarations | [GB input catalog](Resource/Inputs/README.md) | Code-space representation and logical pairing; not distance or fault tolerance |
| Source regression | [Semantic guide](Semantic/README.md) | Bounded checks of a real reversible reduction pattern |
| Source and obligation ledger | [First milestone report](Resource/Reports/FirstMilestone.md) | Exact assumptions, discrepancies and remaining work |

The historical overview retained locally predates this work and refers to modules that are no longer present. It is not evidence for the current milestone.

[All audits](../README.md) · [Literature selection](../../../docs/reference/SHOR_AUDIT_LITERATURE_2026-10-17.md)
