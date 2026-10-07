# CainXu2026: semantic review

[Audit index](../../README.md) · [Program files](..) · [Resource proofs](../Resource/README.md)

Proofs are grouped by the program operation they justify: arithmetic, lookup, preparation, readout, loops and whole-program composition. `Bindings` connects proofs to parsed source.

The program's semantic correctness is `CxTop.cx_top_semantic` in [FullState](FullState/README.md), which chains every called gadget through its parsed pre/postcondition. The other folders hold only the declarations it, the resource proofs, or other papers' proofs use. Existing theorem namespaces are retained; use the file paths below when importing modules.

## Proof categories

| Folder | Lean files |
|---|---:|
| [Arithmetic/Adders](Arithmetic/Adders/README.md) | 5 |
| [Arithmetic/Contracts](Arithmetic/Contracts/README.md) | 2 |
| [Arithmetic/Multiplication](Arithmetic/Multiplication/README.md) | 1 |
| [Arithmetic/QCLA](Arithmetic/QCLA/README.md) | 15 |
| [Arithmetic/Runway](Arithmetic/Runway/README.md) | 1 |
| [Bindings](Bindings/README.md) | 2 |
| [Cleanup](Cleanup/README.md) | 1 |
| [Compilation](Compilation/README.md) | 1 |
| [Composition](Composition/README.md) | 5 |
| [Contracts](Contracts/README.md) | 2 |
| [FullState](FullState/README.md) | 23 |
| [Lookup](Lookup/README.md) | 2 |
| [ModExp](ModExp/README.md) | 6 |
| [Preparation](Preparation/README.md) | 4 |
| [Readout/Fourier](Readout/Fourier/README.md) | 6 |
| [Readout/Outcomes](Readout/Outcomes/README.md) | 4 |
| [Validation](Validation/README.md) | 1 |

## Reports

- [Straddled windows, Ekerå's offset reduction and the recoverable row, September 28](Reports/CAINXU_EKERA_A2_SWITCH_2026_09_28.md)
- [Assertion review, September 24](Reports/CAINXU_ASSERTION_REVIEW_2026_09_24.md) (full-state rows, the program row and the production integration)
