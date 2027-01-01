# CainXuFixedSmallerCode: code and machine inputs

[Back to resource findings](../README.md) · [Guide](../../README.md)

The study compiles the Cain–Xu program on one code, declared here, on the baseline's machine with its factory
outputs laid in that code. The contracts and the parameter point are the baseline's own files, read in place:
[`CainXu2026.sysspec`](../../../CainXu2026/Resource/System/Full/CainXu2026.sysspec) (md5 `f92f628ce84892a0369c8d2235eb6d93`)
and [`CainXu2026.paper_point.inputs`](../../../CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs)
(md5 `55848d9dad49f6a6652e57fc5cde1830`).

## `LP36.qec/`: the `[[468, 36, 20]]` canonical lifted-product code

A stage folder (md5 of the joined text `30488bbf3d84cd6dbf21b682f4e80a7e`), written by
`lp_canonical emit C36 --name LP36 --d 20 --pivots 0,1`. It is the code `LP_36(A, A†)` of the 2 × 3 seed of
Zheng, Zheng, Jiang and Xu (arXiv:2607.28605v2, Example main-soundness-codesign and its Eq. canonical-matrix-C36), over `F2[x]/(x^36 + 1)`:

```text
A = [ 1   1 + x^11 + x^29   1                        ]
    [ 1   0                 x^8 + x^13 + x^16 + x^17 ]
```

| Fact | Value | Evidence |
|---|---|---|
| Qubits, checks | 468; 216 X and 216 Z checks of weight at most 10 | `lp_canonical report C36 --pivots 0,1` |
| Pivot columns, information column | {0, 1}; {2} | the same: `rank B(A[:, {0,1}]) = rank B(A) = 72`, the pivot block is invertible |
| Logical qubits | 36, all canonical: no residual pair | the same |
| Canonical representatives | weight 20 for every `X` and `Z`; a pair meets on one qubit | the same; `Code.check_wf` on the declaration (commutation, rank, symplectic pairing) |
| `gamma_A` (largest column weight of `B(A')^-1`) | 4 | the same; the paper's value |
| Symmetry | `symmetry sigma of LP36 shift=36 labels=1`: the shift moves label `t` to `t + 1` | certificate check A-Y1 (`compiler/test/qec_admission/lp_canonical_tests.ml`) |
| Distance | 20 is the declaration's `d` field, an input | the paper states it from an exhaustive search by a tool this repository does not have. Nothing here proves it; the weight-20 representatives show `d <= 20` |

The other candidates of the paper are declared the same way by the same tool (`C28` `[[952, 112, 17]]`, `C16`
`[[320, 64, 10]]`, `C20` `[[680, 80, 13]]`; their parameters, weights and `gamma_A` are checked in
`compiler/test/qec_admission/lp_canonical_tests.ml`). This study uses `[[468, 36, 20]]` because its distance is the paper's time-efficient
distance, 20, so the baseline's rounds per surgery are unchanged in kind.

## `CainXuFixedSmallerCode.machine`

The baseline's [`CainXu2026.machine`](../../../CainXu2026/Resource/System/Full/CainXu2026.machine) with the two
factory contracts restated for this code (md5 `d5877a7666b1eb594e7298e4c8ab34b2`). Everything else is the baseline's:
permissive capacities (10^12 qubits, gates and decoders), 1,160 factories, and the latencies 10 µs and 20 µs for
one- and two-qubit gates, 400 µs for a measurement, 100 µs for a reset, 1 ms for a decode.

| Field | Baseline | Here | Derivation |
|---|---:|---:|---|
| `factory_ccz` `output_qubits` | 15,834 | 1,404 | three blocks of the processor code, the state's three qubits on label 0 of each: 3 × 468. As in the baseline this is the layout of our `.qec`, not the paper's packed output |
| `factory_ccz` `workspace_qubits` | 46 | 75 | the baseline's rule ([its derivation](../../../CainXu2026/Resource/System/Full/README.md)) with the factory blocks at this code's rate: a block of `P = 1,160` logical qubits has `n = 1,160 · 468 / 36 = 15,080` data qubits and `N = n + (n - k)/2 = 22,040` with its check ancillas; the two blocks that are not outputs and 580 cultivation patches of 73 qubits are 86,420 qubits, 74.5 a state |
| `factory_ccz` `latency` | 240 ms | 240 ms | unchanged: the paper's batch of 240 cycles of 1 ms |
| `factory` `output_qubits` (the T state of the rotation synthesis) | 5,278 | 468 | one block |

The machine is not a proved finite machine: a VM validation on it says the listing's accounting is consistent and
reports the peak the program needs.

## `CainXuFixedSmallerCode.windows.machine`

The machine above with its three bandwidths lifted from 10^6 to 10^12 a microsecond (md5
`5ec8b15b13c5624138329f8288329bc8`): classical data, qubit routing and ancilla. It is the machine of the whole
program with windows and of the 720-Toffoli layer, and of nothing else here.

| Field | `CainXuFixedSmallerCode.machine` | `CainXuFixedSmallerCode.windows.machine` |
|---|---:|---:|
| `classical_data_bandwidth` | 1,000,000 bits/µs | 1,000,000,000,000 bits/µs |
| `qubit_routing_bandwidth` | 1,000,000 qubits/µs | 1,000,000,000,000 qubits/µs |
| `ancilla_bandwidth` | 1,000,000 qubits/µs | 1,000,000,000,000 qubits/µs |

**Why.** The baseline's 10^6 are placeholders ("permissive capacities; not a proved paper machine"), chosen for
40 blocks of LP24. Here the background maintenance of 1,608 blocks alone holds 694,656 bits/µs of classical data,
and a layer of windows over the blocks of a 2,086-bit register reads far more than the rest at once. The staged
compiler refuses that schedule on the first machine, and cannot plan it again within the capacity
(`C6: classical_data_bandwidth load 2617056 at t=0 exceeds the machine's 305344`; `reproduce.sh OUT capacity`
shows the refusal on a layer of 720 Toffolis, 3,196,802 bits/µs against 973,648). With the three fields at the
value the machine's other capacities have, the compiler does not throttle the windows and the VM's verdict
reports what the schedule reserves. A gadget's contract carries the same three budgets, so the contracts of these
listings are generated with them lifted too (`reproduce.sh`, `contracts FILE 1000000000000`).

**The serial listing does not depend on the three fields.** Compiled on the second machine, the installed
serial stage gives the same schedule: the six pieces the VM validates end at the same nanosecond and hold the
same qubits (piece 8: 14,920,606,017,535,817,000 ns, 1,448,154 qubits on both). So a comparison of the windowed
listing on the second machine with the serial listing on the first is a comparison on one machine.
