# Zhou 2025: the machine points

[Back to resource findings](../README.md)

The index of this paper's machine points (`docs/design/PROGRAM_STAGE_FOLDERS.md`, "Machine
points"). There is one point so far, the paper's RSA-2048 estimate at Table II's parameters
([PaperPoint](../Reports/PaperPoint/), machine and inputs in [Inputs](../Inputs/README.md)), and no
sensitivity sweep. Installed by `point_folder install-paper` (ftq_vm/ocaml/points, 2026-10-19; replaced
on 2026-11-09 by the listing whose merges are lattice surgery at full distance);
`point_folder verify ../Reports/PaperPoint --root=. --paper --rerun=RESOURCE_VM` runs the VM again.

| point | verdict | note |
|---|---|---|
| PaperPoint | RESOURCE_VALIDATED | Peak 18,176,493 qubits, runtime 376,623,343,989,959,696 ns (4,359 days), Table II's point on the machine of [Inputs](../Inputs/README.md), each Toffoli through one `\|AutoCCZ>`, every merge lattice surgery at full distance; VM `0a2ebfcc`, 4,242 cpu seconds (4,245 s wall), 1.9 GB with the summary cache bounded (`FORMALRV_VM_CACHE_WORDS=64000000`, `FORMALRV_VM_CACHE_SCOPE=1`, which change memory only), no work limit raised. The listing was compiled by main's compiler at 33231d593 from the `.qec` stage re-lowered at f0391c323 (md5 `d790e6e6`, which main's `prepare_qec` reproduces); whether main's compiler after the closure merge (706c3a69d) reproduces it byte for byte is being checked. The listing before, with product measurements not fault-tolerant at full distance: 18,115,704 qubits, 4,376 days. [Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict) |
