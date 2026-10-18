# Jacinto 2026: the machine points

[Back to resource findings](../README.md)

The index of this paper's machine points (`docs/design/PROGRAM_STAGE_FOLDERS.md`, "Machine
points"). There is one point so far, the paper's monolithic column
([PaperPoint](../Reports/PaperPoint/), machine and inputs in [Inputs](../Inputs/README.md)), and no
sensitivity sweep. Installed by `point_folder install-paper --accept-refusal` (ftq_vm/ocaml/points);
`point_folder verify ../Reports/PaperPoint --root=. --paper --recorded="ERROR NONUNIFORM_LOOP"
--rerun=RESOURCE_VM` runs the VM again.

| point | verdict | note |
|---|---|---|
| PaperPoint | ERROR NONUNIFORM_LOOP | The VM refuses `jcUnlookup`'s unary iteration at full width ("symbolic operator ^ has no closed form here": a power of a loop index it does not split); not a finding about the listing. [Validation.md](../Reports/Validation.md#system-listing-and-vm-verdict) |
