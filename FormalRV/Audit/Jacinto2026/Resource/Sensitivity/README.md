# Jacinto 2026: the machine points

[Back to resource findings](../README.md)

The index of this paper's machine points (`docs/design/PROGRAM_STAGE_FOLDERS.md`, "Machine
points"). There is one point so far, the paper's monolithic column
([PaperPoint](../Reports/PaperPoint/), machine and inputs in [Inputs](../Inputs/README.md)), and no
sensitivity sweep. Installed by `point_folder install-paper --replace` (ftq_vm/ocaml/points,
2026-10-19); `point_folder verify ../Reports/PaperPoint --root=. --paper --rerun=RESOURCE_VM` runs the
VM again.

| point | verdict | note |
|---|---|---|
| PaperPoint | RESOURCE_VALIDATED | Peak 22,786,922 qubits, runtime 2,822,755,148,309,546 ns (32.7 days), the monolithic column's machine; 1,014 cpu seconds. [Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict) |
