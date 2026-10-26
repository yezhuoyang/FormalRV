# Zhou 2025: the machine points

[Back to resource findings](../README.md)

The index of this paper's machine points (`docs/design/PROGRAM_STAGE_FOLDERS.md`, "Machine
points"). There is one point so far, the paper's RSA-2048 estimate at Table II's parameters
([PaperPoint](../Reports/PaperPoint/), machine and inputs in [Inputs](../Inputs/README.md)), and no
sensitivity sweep. Installed by `point_folder install-paper` (ftq_vm/ocaml/points, 2026-10-19);
`point_folder verify ../Reports/PaperPoint --root=. --paper --rerun=RESOURCE_VM` runs the VM again.

| point | verdict | note |
|---|---|---|
| PaperPoint | RESOURCE_VALIDATED | Peak 18,115,704 qubits, runtime 378,129,354,174,176,400 ns (4,376 days), Table II's point on the machine of [Inputs](../Inputs/README.md), each Toffoli through one `\|AutoCCZ>`; 4,031 cpu seconds. [Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict) |
