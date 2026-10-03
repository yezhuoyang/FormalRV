# GidneyEkera2021: resource review

[Audit index](../../README.md) · [Program files](..) · [Semantic proofs](../Semantic/README.md)

`Logical` contains source-level operation counts and logical resource contracts. `System` contains physical-machine resource obligations. Logical counts alone do not establish a full physical-qubit or execution-time bound.

Machine inputs and independent OCaml VM reports are in the [shared paper-input catalog](../../Resource/PaperInputs/README.md). See its [current status](../../Resource/PaperInputs/OCAML_RESOURCE_STATUS.md) for the distinction between admitted components and unfinished full workloads.

- [Full distance-27 QEC input and limitations](../../Resource/PaperInputs/GE2021/README.md)
- [RSA-width readout component](../../Resource/PaperInputs/GE2021/ResourceScale/README.md)
- [Dense-data capacity rejection](../../Resource/PaperInputs/GE2021/FullDataCapacity/README.md)
- [Current execution-input conflicts and full SysProg initial-data rejection](../../Resource/PaperInputs/GE2021/ExecutionReadiness/README.md)
- [Hash-bound execution-input audit](Reports/EXECUTION_INPUT_AUDIT.json), reproduced by [the input checker](Tools/check_execution_inputs.py)
- [Staged sequential-workspace repair and executable checks](Reports/WORKSPACE_REUSE.md)
- [Staged exponent-boundary repair and executable checks](Reports/EXPONENT_BOUNDARIES.md)
- [Complete physical candidate: padded runways, recycled exponents and explicit rotations](Reports/FULL_GE2021.md)
- [Fresh-agent handoff, active build and remaining work](Reports/GE2021_HANDOFF_2026_09_24.md)
- [Runtime gap after scheduling: what is ours, the model's and the paper's (updated 2026-09-30)](Reports/RUNTIME_GAP_ATTRIBUTION_2026_09_29.md)
- [Gaps against the paper and their sensitivity to the machine spec (2026-10-02)](Reports/GAP_AND_SENSITIVITY_2026_10_02.md)

## Proof categories

| Folder | Lean files |
|---|---:|
| [Logical/Gadgets](Logical/Gadgets/README.md) | 7 |
| [Logical/Readout](Logical/Readout/README.md) | 1 |
| [Logical/Summary](Logical/Summary/README.md) | 1 |
| [Logical/Runway](Logical/Runway/README.md) | 9 |
