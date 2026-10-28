# GidneyEkera2021Fixed: the intermediate steps

[Resource findings, the steps table](../../README.md#the-steps)

The compiles between step 1 ([`Sensitivity/ge2021_point_d31`](../../Sensitivity/ge2021_point_d31), VM-validated)
and the point of record ([`PaperPoint`](../PaperPoint), VM-validated). Each folder keeps the
compiler's report (`compile.report.json`: options, md5 of the `.qec`, machine and inputs, the
program's runtime and qubits, the root precheck against the machine), the machine and the inputs
it was compiled on, and the VM's verdict (`vm.json`). The listings are not kept. Every machine
prices the decode and factory times at `d = 31` (15.136 µs, two decoders per tile, 155 µs;
[`DistanceLaw.lean`](../../Runtime/DistanceLaw.lean) proves it of each `step.machine`), and each step
was compiled and judged with the point of record's compiler and VM sources (328924f5f). These
folders record how the point was found. `classical-headroom` only at the point of record. Before the
times were scaled (b3bf3e451, 10 µs and one decoder per tile) the four steps scheduled 8.157, 6.464,
6.808 and 4.758 days, and step 2 ran out of decoders first (12,384 of 12,276).

| folder | `.qec` | machine | inputs | runtime (compiler) | VM | listing md5 |
|---|---|---|---|---:|---|---|
| `2_w33_s512` | GE2021's thirteen options at d = 31 (`485351fa…`) | title rule at d = 31, 198 × 62, 28 factories, 24,552 decoders | (3, 3, 512, 42), the RSA challenge modulus (as GE2021's execution inputs) | 8.351 d | `classical_data_bandwidth: reservation 23777280 exceeds limit 23569920` | `ac9a705f…` |
| `3_w33_s512_rl` | + `reset-read-linear` (`390c4749…`, the point of record's) | as above | as above | 6.583 d | `classical_data_bandwidth: reservation 23960940 exceeds limit 23569920` | `38e7dfbb…` |
| `4a_w33_s256_b240` | as above | 240 × 62, 28 factories, 29,760 decoders | (3, 3, 256, 44), the point of record's | 6.927 d | `classical_data_bandwidth: reservation 29259415 exceeds limit 28569600` | `74f57c7f…` |
| `4b_w33_s256_b240f36` | as above | 240 × 62, 36 factories, 29,760 decoders | as above | 4.876 d | `classical_data_bandwidth: reservation 29359255 exceeds limit 28569600` | `e315c7aa…` |

The point of record is 4b's schedule on 248 × 62 tiles (`classical-headroom=952320` holds the
scheduler to the 240-column board's classical capacity).
