# GidneyEkera2021Fixed: the intermediate steps

[Resource findings, the steps table](../../README.md#the-steps)

The compiles between step 1 ([`Sensitivity/ge2021_point_d31`](../../Sensitivity/ge2021_point_d31), VM-validated)
and the point of record ([`PaperPoint`](../PaperPoint), VM-validated). Each folder keeps the
compiler's report (`compile.report.json`: options, md5 of the `.qec`, machine and inputs, the
program's runtime and qubits, the root precheck against the machine), the machine and the inputs
it was compiled on, and, where the VM was run, its verdict. The listings are not kept. Compiled at
b3bf3e451 on machines with GE2021's 10 µs decode and one decoder per tile, before the study's times
were scaled with the distance (2026-10-26); step 1 and the point of record were compiled again on
the scaled machines, and these folders record how the point was found. `classical-headroom` only at
the point of record.

| folder | `.qec` | machine | inputs | runtime (compiler) | VM | listing md5 |
|---|---|---|---|---:|---|---|
| `2_w33_s512` | GE2021's thirteen options at d = 31 (`485351fa…`) | title rule at d = 31, 198 × 62, 28 factories | (3, 3, 512, 42), the RSA challenge modulus (as GE2021's execution inputs) | 8.157 d | `decoders: reservation 12384 exceeds limit 12276` | `ba5aea3d…` |
| `3_w33_s512_rl` | + `reset-read-linear` (`390c4749…`, the point of record's) | as above | as above | 6.464 d | not run (root precheck: 12,302 of 12,276 decoders) | `30d31f47…` |
| `4a_w33_s256_b240` | as above | 240 × 62, 28 factories | (3, 3, 256, 44), the point of record's | 6.808 d | not run (seven pieces at once: 28 factories) | `3fc3ddb5…` |
| `4b_w33_s256_b240f36` | as above | 240 × 62, 36 factories | as above | 4.758 d | `classical_data_bandwidth: reservation 29359255 exceeds limit 28569600` | `ed2b28f2…` |

The point of record is 4b's schedule on 248 × 62 tiles (`classical-headroom=952320` holds the
scheduler to the 240-column board's classical capacity).
