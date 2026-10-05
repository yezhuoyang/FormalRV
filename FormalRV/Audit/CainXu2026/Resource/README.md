# CainXu2026: resource review

[Audit index](../../README.md) · [Program files](..) · [Semantic proofs](../Semantic/README.md)

`Logical` contains source-level operation counts and logical resource contracts. `System` contains physical-machine resource obligations. Logical counts alone do not establish a full physical-qubit or execution-time bound.

Machine inputs and independent OCaml VM reports are in the [shared paper-input catalog](../../Resource/PaperInputs/README.md). See its [current status](../../Resource/PaperInputs/OCAML_RESOURCE_STATUS.md) for the distinction between admitted components and unfinished full workloads.

- [LP24 and BB18 extraction](../../Resource/PaperInputs/components/CainXu2026Codes/README.md)
- [Surface-7 cultivation component inputs](../../Resource/PaperInputs/components/CainXu2026Surface7)
- [Gap report and machine-spec sensitivity on the full compiled program, 2026-10-05](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_05.md); [notes](Reports/gap_audit_notes_2026_10_05); [scripts](Tools/gap_audit_2026_10_05)
- (superseded) [Gap report, 2026-10-02](Reports/CAINXU_GAP_AND_SENSITIVITY_2026_10_02.md): ranked gaps with owner and evidence level; [reader and verifier notes](Reports/gap_audit_notes_2026_10_02); [scripts](Tools/gap_audit_2026_10_02)
- [Stage folders `CainXu2026Kernel.qppm`, `.qec`, `.sysprog` of the PBC kernel (build lists, provenance, inputs, VM report)](System/README.md)

## Proof categories

| Folder | Lean files |
|---|---:|
| [Logical/Gadgets](Logical/Gadgets/README.md) | 7 |
| [Logical/Summary](Logical/Summary/README.md) | 1 |
