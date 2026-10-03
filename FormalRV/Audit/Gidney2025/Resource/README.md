# Gidney2025: resource review

[Audit index](../../README.md) · [Program files](..) · [Semantic proofs](../Semantic/README.md)

`Logical` contains source-level operation counts and logical resource contracts. `System` contains physical-machine resource obligations. Logical counts alone do not establish a full physical-qubit or execution-time bound.

Machine inputs and independent OCaml VM reports are in the [shared paper-input catalog](../../Resource/PaperInputs/README.md). See its [current status](../../Resource/PaperInputs/OCAML_RESOURCE_STATUS.md) for the distinction between admitted components and unfinished full workloads.

- [Surface-25 hot-patch components](../../Resource/PaperInputs/components/Gidney2025Surface25)
- [Repeated Surface-25 components](../../Resource/PaperInputs/components/Gidney2025Surface25Fast)

## Proof categories

| Folder | Lean files |
|---|---:|
| [Logical/Gadgets](Logical/Gadgets/README.md) | 11 |
| [Logical/Loop3A2](Logical/Loop3A2/README.md) | 6 |
| [Logical/Summary](Logical/Summary/README.md) | 1 |
| [Logical/Witnesses](Logical/Witnesses/README.md) | 4 |
| [System/Surface25/Admission](System/Surface25/Admission/README.md) | 10 |
| [System/Surface25/Certificates](System/Surface25/Certificates/README.md) | 5 |
| [System/Surface25/Ownership](System/Surface25/Ownership/README.md) | 10 |
| [System/Surface25/RepeatedCalls](System/Surface25/RepeatedCalls/README.md) | 16 |
| [System/Surface25/Source](System/Surface25/Source/README.md) | 11 |

## Paper machine and reports

- [Paper system machine](Inputs/Paper/README.md): `paper.machine`, `gadgets.sysspec` and their derivation from the paper.
- [Faithfulness ledger](Reports/FAITHFULNESS_LEDGER.md): each paper assumption against the audit's program, machine and compilation; gaps and artifacts.
- [Runtime attribution](Reports/RUNTIME_ATTRIBUTION.md): what the VM runs have established; no runtime figure yet.

## Tools

- [gidney2025_cost.py](Tools/GridSearch/gidney2025_cost.py)
- [prime_set.py](Tools/GridSearch/prime_set.py)
- [make_paper_machine.py](Tools/Staged/make_paper_machine.py), [make_paper_inputs.py](Tools/Staged/make_paper_inputs.py): the paper machine and the VM's execution inputs at the RSA-2048 point
