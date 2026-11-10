# CainXuFixedSmallerCode: the serial listing of the whole program

[Resource findings](../README.md) · [Guide](../../README.md) · [Inputs](../Inputs/README.md) · [The baseline's listing](../../../CainXu2026/Resource/System/README.md)

The whole Cain–Xu program, lowered to LP36 blocks one measurement after another (no window) and compiled to a
timed listing at the paper point. It measures what the code and its light logical operators change before any
parallel surgery, on the same recipe as the baseline's listing.

## The stages

| Stage | Gadgets | md5 of the joined text (LF) | Made by |
|---|---|---|---|
| `CainXuFixedSmallerCode.prog/` | 63, through the `use` | `8701fd6aa3eedc4e2a9e673af614d153` | authored: one line |
| `CainXuFixedSmallerCode.qppm/` | 63 | `fe4056ef881c3e63d5d2e3d7c235ca2d` (the baseline's) | `prepare_mapped_qppm --ccx-open` |
| `CainXuFixedSmallerCode.qec/` | 73 | `9c5e38441ef912c8d93db55404a67f41` (950,350 bytes) | `prepare_qec --code LP36 --distance 20`, the baseline's twelve options |
| `CainXuFixedSmallerCode.sysprog/` | 87 and `program` | `d34576ae03f23a2b9e565a588f74fbb8` (7,651,393 bytes, 31,055 lines) | the staged compiler |

`reproduce.sh OUT stages` and `reproduce.sh OUT listing` run the commands and compare each result with the
installed stage.

## How the listing is compiled

`qec_sys_staged` on the joined `.qec`, [`../Inputs/CainXuFixedSmallerCode.machine`](../Inputs/README.md), the
baseline's contracts `CainXu2026.sysspec` and the baseline's paper point, with the baseline's options and
environment less one option:

`pack-calls, unroll-small, pipeline-loops, colour-rounds, parallel-decode, cat-checks, route-rounds, trip-clocks,
round-major, peel-first, actual-services, layered-rounds, pack-loops, late-items, adaptive-pitch,
independent-trips, fan-ladders, presence-split, dyadic-clocks, min-arms, reserve-maintenance, factory-holds,
distance-loops`, maintenance `background`, `SYSC_CLEAN_MEMO=1 SYSC_C5=off OCAMLRUNPARAM=s=8M`. 142 s, 2.5 GB.

**`call-ranges` is left out.** The baseline prints the inverse transform's loop over the exponent wires as 11
ranges, cut where a wire's rotations cross a block boundary; with 36 wires a block instead of 1,480 the same
pass cuts the loop at every 36th wire, and the compile did not finish in 30 minutes and 10 GB. Without the option
the transform is one loop over the 3,029 exponent wires, which the compiler times but the VM has to walk
rotation by rotation (89,940 rotations; about 13 hours for the baseline's listing before it had the ranges).

What the compiler reports about its listing:

| Report line | Count |
|---|---|
| Templates (`C2`) | 864 helper checks and 305 merges match the declared code `LP36` |
| Capacity (`C6`) | 2,463 scheduled segments within every machine service and the live-ancilla budget |
| Qubits (`C6`) | the data register is 752,544 qubits and the measure qubits of its maintained blocks 694,656 |
| Keeps (`K4` to `K6`) | 264 unit comparisons |
| Listing demand (`L2`) | 74 units; 326 census entries equal the `.qec`'s demand, 44 exceed it (decoded-syndrome entries) |
| Allocation separations (`C5`) | not run (`SYSC_C5=off`), as for the baseline |

## The VM's verdict at the paper point

The resource VM of this tree (`ftq_vm/ocaml/resource_vm.ml`, source sha1 `0a2ebfcc`), run as for the baseline:
`--json --validate-resources --provenance --inputs` the paper point, `FORMALRV_VM_ACTUAL_SERVICES=1
FORMALRV_VM_STRUCTURE_LIMIT=4000000000`, one top-level statement of the program at a time (`--statement K`).
The runtime bound a piece reports is the program's time at the end of its statement, so the last statement's
bound is the program's, provided every statement before it is validated.

| Piece | What | Verdict | Runtime bound at its end (ns) | Peak qubits | VM cpu (s) |
|---|---|---|---:|---:|---:|
| 1 | first coset preparation | `RESOURCE_VALIDATED` | 6,977,501,674,256,000 | 1,473,589 | 23 |
| 2 | second coset preparation | `RESOURCE_VALIDATED` | 13,955,003,348,512,000 | 1,473,589 | 23 |
| 3 | Hadamards | `RESOURCE_VALIDATED` | 13,955,462,723,623,000 | 1,449,307 | 2 |
| 4 | `X(ctrlWire)` | `RESOURCE_VALIDATED` | 13,955,462,723,624,000 | 1,447,200 | 0 |
| 5 | the modular exponentiation `cxModExp` | **no verdict**: the walk was stopped after 102 cpu-minutes | | | |
| 6 | the inverse Fourier transform `cxIQFT` | **no verdict**: not run | | | |
| 7 | the exponent measurement | `RESOURCE_VALIDATED` | 14,920,605,918,635,606,000 | 1,449,095 | 3 |
| 8 | the final measurement loop | `RESOURCE_VALIDATED` | 14,920,606,017,535,817,000 | 1,448,154 | 2 |

Receipts: [`Pieces/`](Pieces), one VM report per validated piece; each names the listing by md5
(`d34576ae03f23a2b9e565a588f74fbb8`) and the VM by source hash.

**What this establishes.** The listing's end, 14,920,606,017,535,817,000 ns (172,692 days, 472.8 years), is the
compiler's schedule. The VM has validated six of the program's eight statements against every contract of the
listing and the machine's capacities, with no gadget contract inferred: the two coset preparations, the
Hadamards, `X(ctrlWire)` and the two measurement statements. The largest reservations over the validated pieces
are 558,780 concurrent gates, 1,669 decoders, one factory at a time and 720,576 bits/µs of classical data. The
peak of 1,473,589 qubits is the 1,447,200 resident qubits of 1,608 blocks (data and measure qubits) and at most
26,389 live ancillas.

**What it does not.** Statements 5 and 6 have no verdict, and they are 99.9% of the schedule: between the end
of statement 4 and the end of statement 7 (the exponentiation, the transform and the exponent measurement) the
listing spends 14,906,650,455,912 ms of its 14,920,606,017,536. So the runtime of this listing is the compiler's
figure, not a VM verdict. The VM walks a
loop over the wires once for each run of wires in one block; with 36 wires a block instead of 1,480 the
baseline's 23-minute walk of the exponentiation did not end in 102 minutes here. The serial schedule is in any
case an upper bound of this lowering, not a statement about the paper's schedule, and the machine's capacities
are permissive.

## Against the baseline

| | CainXu2026 (LP24) | This listing (LP36) | Ratio |
|---|---:|---:|---:|
| Runtime bound | 80,178,156,211,480,799,000 ns | 14,920,606,017,535,817,000 ns | 0.186 |
| Peak qubits | 400,371 | 1,473,589 | 3.68 |
| Blocks; data qubits | 40; 211,120 | 1,608; 752,544 | 3.56 |
| Listing | 721 MB | 7.7 MB | |
| Rounds per surgery | 24 | 20 | |

The serial schedule is 5.4 times shorter because a logical operator is measured on 20 qubits of a 468-qubit
block for 20 rounds, where the baseline measures representatives of 398 (Z) and 1,274 (X) sites on average on a
5,278-qubit block for 24 rounds. It needs 3.7 times the qubits because the code's rate is 7.7% against LP24's 28%.
