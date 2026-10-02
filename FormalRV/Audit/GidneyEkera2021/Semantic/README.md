# GidneyEkera2021: semantic review

[Audit index](../../README.md) · [Program files](..) · [Resource proofs](../Resource/README.md)

Proofs are grouped by the program operation they justify: arithmetic, lookup, preparation, readout, loops and whole-program composition. `Bindings` connects proofs to parsed source; `Validation` contains regression and counterexample checks.

`Reports` preserves earlier gap maps and handoff notes. They are historical records, not current resource certificates. Existing theorem namespaces are retained for compatibility; use the file paths below when importing modules.

## Proof categories

| Folder | Lean files |
|---|---:|
| [Arithmetic/Adders](Arithmetic/Adders/README.md) | 2 |
| [Arithmetic/Contracts](Arithmetic/Contracts/README.md) | 5 |
| [Arithmetic/Multiplication](Arithmetic/Multiplication/README.md) | 1 |
| [Arithmetic/PhaseProducts](Arithmetic/PhaseProducts/README.md) | 9 |
| [Arithmetic/Runway](Arithmetic/Runway/README.md) | 1 |
| [Arithmetic/Swap](Arithmetic/Swap/README.md) | 1 |
| [Bindings](Bindings/README.md) | 3 |
| [Compilation](Compilation/README.md) | 5 |
| [Composition](Composition/README.md) | 1 |
| [Contracts](Contracts/README.md) | 3 |
| [FullState/Core](FullState/Core/README.md) | 5 |
| [FullState/Arithmetic](FullState/Arithmetic/README.md) | 13 |
| [FullState/Preparation](FullState/Preparation/README.md) | 3 |
| [FullState/Lookup](FullState/Lookup/README.md) | 32 |
| [FullState/ModExp](FullState/ModExp/README.md) | 20 |
| [FullState/Readout](FullState/Readout/README.md) | 10 |
| [FullState/Top](FullState/Top/README.md) | 20 |
| [Lookup](Lookup/README.md) | 14 |
| [ModExp](ModExp/README.md) | 21 |
| [Preparation](Preparation/README.md) | 9 |
| [Readout/Fourier](Readout/Fourier/README.md) | 9 |
| [Readout/Outcomes](Readout/Outcomes/README.md) | 9 |
| [Validation](Validation/README.md) | 6 |
| [Validation/ZeroTable](Validation/ZeroTable/README.md) | 4 |
| [Compilation/Admission](Compilation/Admission/README.md) | 6 |
| [FullState/Runway](FullState/Runway/README.md) | 31 |

## Reports

- [Ekerå's offset reduction and the recoverable success row, September 28](Reports/GE2021_EKERA_A2_SWITCH_2026_09_28.md)
- [Logical proof assignment, September 24](Reports/AGENT_PROMPT_2026_09_24.md)
- [Assertion inventory, September 24](Reports/GE2021_ASSERTION_INVENTORY_2026_09_24.md)
- [Record origins at the declaration context, September 24](Reports/GE2021_RECORD_ORIGIN_2026_09_24.md)
- [Semantic handoff, September 24](Reports/GE2021_SEMANTIC_HANDOFF_2026_09_24.md)
- [CANONICAL_OBJECTS](Reports/CANONICAL_OBJECTS.md)
- [GE2021_CLOSE_PLAN](Reports/GE2021_CLOSE_PLAN.md)
- [GE2021_FAITHFULNESS_GAP_MAP](Reports/GE2021_FAITHFULNESS_GAP_MAP.md)
- [PreviousOverview](Reports/PreviousOverview.md)
- [SESSION_HANDOFF_2026-07-22](Reports/SESSION_HANDOFF_2026-07-22.md)

## Proof-specific inputs

These inputs support individual contracts; the canonical full program remains at the paper root.

- [GE2021.readout_resource.prog](Inputs/GE2021.readout_resource.prog)
