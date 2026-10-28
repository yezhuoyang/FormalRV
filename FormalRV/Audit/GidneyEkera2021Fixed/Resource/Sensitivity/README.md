# GidneyEkera2021Fixed: other machine points

[Resource findings](../README.md)

Each folder is one compiled point beside the [point of record](../Reports/PaperPoint), installed by
`point_folder install` (`ftq_vm/ocaml/points`). It holds the point's machine, the reference to its
execution inputs, the listing, the compiler's report and the VM's verdict (default mode,
`--json --validate-resources --require-specs`). `point_folder verify DIR --root=. --rerun=RESOURCE_VM`
runs the VM again.

| point | verdict | per run | what it is |
|---|---|---:|---|
| `ge2021_point_d31` | RESOURCE_VALIDATED | 16.566 d (1,431,260,475,833,160 ns), peak 23,338,837 of 25,141,248 qubits, 21,695 of 24,552 decoders | step 1 of the [steps](../README.md#the-steps): GE2021's own parameter point (`GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs`), its `.qppm` lowered at `--distance 31` with GE2021's thirteen `prepare_qec` options (`.qec` md5 `485351fab5f72db40869520816ce6096`, no `reset-read-linear`), on GE2021's title-machine rule at `d = 31` (198 × 62 tiles, two decoders per tile, a 15.136 µs decode: the study's distance-scaled times, [Inputs](../Inputs/README.md)), with GE2021's 25 System options. At GE2021's laws at `d = 31` its locations give `Λ ≈ 0.142` (9,493 blocks for the run, `N_T = 2,740,247,833`, `N_L = 9,688,187,154,868`) and about 1.16 runs: about 19.2 days. With one decoder per tile and a 10 µs decode it was 15.958 days per run, about 18.5 days. |
