# GE2021: sensitivity of the audited runtime to the machine (2026-10-15)

[Paper point](PaperPoint) · [Machine points](../Sensitivity/README.md) · [Data](SENSITIVITY_2026_10_15.json) · [Resource guide](../README.md)

## Summary

The listing of record runs **14.23 days** on the machine behind the paper's title estimate (19,248,768 qubits, peak 17,737,805). Each machine point below changes one service of that machine and is compiled and walked again: **56 points are validated by the independent VM** (in every one its runtime bound equals the compiler's: 56 of 56), 4 is refused by the VM, 3 are below a floor where no schedule exists, and 14 are still running.

These are measured schedules of one compiler (upper bounds on what the machine needs; a better scheduler could do better), not the analytic slowdown model `max(1, D/S)` of the ResourceVC figure. The axes are the figure's six panels.

## Method

- **Program and recipe.** `GE2021.qec` compiled by the staged compiler at 5d5a84ae with the paper point's 25 options (`scripts/regenerate_paper_listings.py`, GE2021 entry). One service of `paper_title.machine` changed per point.

- **Verdict.** The resource VM (`ftq_vm/ocaml`, default mode, `--json --validate-resources --require-specs`) walks each listing on its own machine. A point counts only when the VM validates it.

- **Re-planning.** When the VM refuses a plan with `CAPACITY_NOT_ADMITTED` (a reservation above the machine), the point is compiled again with `<service>-headroom=K`, K the excess the VM reported; the scheduler holds K units back and the listing keeps the machine. Re-planning stops when the excess does not shrink, and the VM's refusal is kept.

- **Floors.** Background maintenance of the 9,493 idle `d = 27` blocks (1,075 ns rounds, a 10-round decode window) needs 9,493 decoders, 13,821,808 bits/µs of syndrome bandwidth, 27,643,616 ancilla qubits/µs and 6,683,072 gates in flight; with the largest single operation on top (130 decoders, 132,496 bits/µs) no schedule exists below about 9,623 decoders or 139.5 lanes.

## Results by panel

### (a) decoder pool

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| bits/µs per decoder | 1456 (728) | [decoder_bandwidth_1456](../Sensitivity/decoder_bandwidth_1456) | RESOURCE_VALIDATED | 12.94 | -9% | 17,737,805 | — |
| decoders | 9493 (12276) | a_dec_9493 | compile refused: one operation demands 91 of decoders, above the machine's 0 | — | — | — | — |
| decoders | 9600 (12276) | a_dec_9600 | compile refused: one operation demands 130 of decoders, above the machine's 107 | — | — | — | — |
| decoders | 9800 (12276) | [decoders_9800](../Sensitivity/decoders_9800) | RESOURCE_VALIDATED | 23.44 | +65% | 15,351,367 | `decoder-headroom=38` |
| decoders | 10000 (12276) | [decoders_10000](../Sensitivity/decoders_10000) | RESOURCE_VALIDATED | 21.95 | +54% | 15,351,367 | `decoder-headroom=63` |
| decoders | 10500 (12276) | [decoders_10500](../Sensitivity/decoders_10500) | RESOURCE_VALIDATED | 18.09 | +27% | 15,351,367 | `decoder-headroom=125` |
| decoders | 11000 (12276) | [decoders_11000](../Sensitivity/decoders_11000) | RESOURCE_VALIDATED | 15.00 | +5% | 16,001,581 | `decoder-headroom=127` |
| decoders | 11500 (12276) | [decoders_11500](../Sensitivity/decoders_11500) | RESOURCE_VALIDATED | 14.75 | +4% | 16,435,637 | `decoder-headroom=127` |
| decoders | 14000 (12276) | [decoders_14000](../Sensitivity/decoders_14000) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | — |
| decoders | 16000 (12276) | [decoders_16000](../Sensitivity/decoders_16000) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | — |
| decoders | 20000 (12276) | [decoders_20000](../Sensitivity/decoders_20000) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | — |
| decoders | 24552 (12276) | [decoders_24552](../Sensitivity/decoders_24552) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | — |

### (b) syndrome transport

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| classical bandwidth (100 Gbit/s lanes) | 139.0 (178.7) | b_cbw_13900000 | compile refused: one operation demands 132496 of classical_data_bandwidth, above the machine's 78192 | — | — | — | — |
| classical bandwidth (100 Gbit/s lanes) | 143.0 (178.7) | [classical_bandwidth_14300000](../Sensitivity/classical_bandwidth_14300000) | RESOURCE_VALIDATED | 23.72 | +67% | 14,290,629 | `classical-headroom=46300` |
| classical bandwidth (100 Gbit/s lanes) | 152.0 (178.7) | [classical_bandwidth_15200000](../Sensitivity/classical_bandwidth_15200000) | RESOURCE_VALIDATED | 18.50 | +30% | 15,133,469 | `classical-headroom=136776` |
| classical bandwidth (100 Gbit/s lanes) | 161.0 (178.7) | [classical_bandwidth_16100000](../Sensitivity/classical_bandwidth_16100000) | ERROR CAPACITY_NOT_ADMITTED | — | — | — | `classical-headroom=184352` |
| classical bandwidth (100 Gbit/s lanes) | 170.0 (178.7) | [classical_bandwidth_17000000](../Sensitivity/classical_bandwidth_17000000) | ERROR CAPACITY_NOT_ADMITTED | — | — | — | `classical-headroom=131808` |
| classical bandwidth (100 Gbit/s lanes) | 268.1 (178.7) | [classical_bandwidth_26810784](../Sensitivity/classical_bandwidth_26810784) | RESOURCE_VALIDATED | 14.23 | -0% | 17,737,805 | — |
| classical bandwidth (100 Gbit/s lanes) | 357.5 (178.7) | [classical_bandwidth_35747712](../Sensitivity/classical_bandwidth_35747712) | RESOURCE_VALIDATED | 14.23 | -0% | 17,737,805 | — |
| classical bandwidth (100 Gbit/s lanes) | 715.0 (178.7) | [classical_bandwidth_71495424](../Sensitivity/classical_bandwidth_71495424) | RESOURCE_VALIDATED | 14.23 | -0% | 17,737,805 | — |

### (c) control response

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| Pauli-frame update (ns) | 10 (40) | [frame_update_10](../Sensitivity/frame_update_10) | RESOURCE_VALIDATED | 13.49 | -5% | 17,737,805 | `classical-headroom=128992` |
| Pauli-frame update (ns) | 20 (40) | [frame_update_20](../Sensitivity/frame_update_20) | RESOURCE_VALIDATED | 13.74 | -4% | 17,737,805 | — |
| Pauli-frame update (ns) | 80 (40) | [frame_update_80](../Sensitivity/frame_update_80) | RESOURCE_VALIDATED | 15.23 | +7% | 17,737,805 | — |
| Pauli-frame update (ns) | 160 (40) | [frame_update_160](../Sensitivity/frame_update_160) | RESOURCE_VALIDATED | 17.23 | +21% | 17,737,805 | — |
| Pauli-frame update (ns) | 400 (40) | [frame_update_400](../Sensitivity/frame_update_400) | RESOURCE_VALIDATED | 23.22 | +63% | 17,737,805 | — |
| decode latency (µs) | 1.0 (10) | [decode_latency_1000](../Sensitivity/decode_latency_1000) | RESOURCE_VALIDATED | 13.19 | -7% | 17,737,805 | — |
| decode latency (µs) | 2.0 (10) | [decode_latency_2000](../Sensitivity/decode_latency_2000) | RESOURCE_VALIDATED | 13.30 | -7% | 17,737,805 | — |
| decode latency (µs) | 5.0 (10) | [decode_latency_5000](../Sensitivity/decode_latency_5000) | RESOURCE_VALIDATED | 13.64 | -4% | 17,737,805 | — |
| decode latency (µs) | 10.5 (10) | [decode_latency_10500](../Sensitivity/decode_latency_10500) | RESOURCE_VALIDATED | 14.29 | +0% | 17,737,805 | — |
| decode latency (µs) | 20.0 (decoders 21,769) (10) | [decode_latency_20000_decoders_21769](../Sensitivity/decode_latency_20000_decoders_21769) | RESOURCE_VALIDATED | 15.42 | +8% | 17,737,805 | — |
| decode latency (µs) | 30.0 (decoders 31,262) (10) | [decode_latency_30000_decoders_31262](../Sensitivity/decode_latency_30000_decoders_31262) | ERROR CAPACITY_NOT_ADMITTED | — | — | — | `decoder-headroom=55` |
| decode latency (µs) | 50.0 (decoders 50,248) (10) | [decode_latency_50000_decoders_50248](../Sensitivity/decode_latency_50000_decoders_50248) | ERROR CAPACITY_NOT_ADMITTED | — | — | — | `decoder-headroom=345` |
| decode latency (µs) | 100.0 (decoders 97,713) (10) | [decode_latency_100000_decoders_97713](../Sensitivity/decode_latency_100000_decoders_97713) | RESOURCE_VALIDATED | 28.00 | +97% | 16,113,921 | `decoder-headroom=1300` |

### (d) magic-state service

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| factories (135 µs each) | 1 (28) | [factories_1](../Sensitivity/factories_1) | RESOURCE_VALIDATED | 27.64 | +94% | 15,351,367 | — |
| factories (135 µs each) | 7 (28) | [factories_7](../Sensitivity/factories_7) | RESOURCE_VALIDATED | 18.38 | +29% | 15,351,367 | — |
| factories (135 µs each) | 14 (28) | [factories_14](../Sensitivity/factories_14) | RESOURCE_VALIDATED | 14.91 | +5% | 15,657,397 | — |
| factory latency (µs), 28 factories | 13.5 (135) | [magic_latency_13500](../Sensitivity/magic_latency_13500) | RESOURCE_VALIDATED | 12.52 | -12% | 17,737,805 | — |
| factory latency (µs), 28 factories | 33.75 (135) | [magic_latency_33750](../Sensitivity/magic_latency_33750) | RESOURCE_VALIDATED | 12.69 | -11% | 17,737,805 | — |
| factory latency (µs), 28 factories | 67.5 (135) | [magic_latency_67500](../Sensitivity/magic_latency_67500) | RESOURCE_VALIDATED | 12.99 | -9% | 17,737,805 | — |
| factory latency (µs), 28 factories | 101.25 (135) | [magic_latency_101250](../Sensitivity/magic_latency_101250) | RESOURCE_VALIDATED | 13.51 | -5% | 17,737,805 | — |
| factory latency (µs), 28 factories | 202.5 (135) | [magic_latency_202500](../Sensitivity/magic_latency_202500) | RESOURCE_VALIDATED | 15.68 | +10% | 17,737,805 | — |
| factory latency (µs), 28 factories | 270.0 (135) | [magic_latency_270000](../Sensitivity/magic_latency_270000) | RESOURCE_VALIDATED | 17.12 | +20% | 17,737,805 | — |
| factory latency (µs), 28 factories | 405.0 (135) | [magic_latency_405000](../Sensitivity/magic_latency_405000) | RESOURCE_VALIDATED | 20.01 | +41% | 17,737,805 | — |
| factory latency (µs), 28 factories | 540.0 (135) | [magic_latency_540000](../Sensitivity/magic_latency_540000) | RESOURCE_VALIDATED | 22.90 | +61% | 17,737,805 | — |
| factory latency (µs), 28 factories | 1350.0 (135) | [magic_latency_1350000](../Sensitivity/magic_latency_1350000) | RESOURCE_VALIDATED | 40.23 | +183% | 17,737,805 | — |

### (e) routing and reset

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| reset (ns) | 500 (250) | [reset_500](../Sensitivity/reset_500) | RESOURCE_VALIDATED | 15.14 | +6% | 17,737,805 | — |
| route latency (ns) | 1 (100) | [route_latency_1](../Sensitivity/route_latency_1) | RESOURCE_VALIDATED | 44.22 | +211% | 15,351,367 | — |
| route latency (ns) | 3 (100) | [route_latency_3](../Sensitivity/route_latency_3) | RESOURCE_VALIDATED | 23.54 | +65% | 15,351,367 | — |
| route latency (ns) | 10 (100) | [route_latency_10](../Sensitivity/route_latency_10) | RESOURCE_VALIDATED | 16.55 | +16% | 17,737,805 | — |
| route latency (ns) | 30 (100) | [route_latency_30](../Sensitivity/route_latency_30) | RESOURCE_VALIDATED | 13.92 | -2% | 17,737,805 | — |
| route latency (ns) | 300 (100) | [route_latency_300](../Sensitivity/route_latency_300) | RESOURCE_VALIDATED | 16.08 | +13% | 17,737,805 | `classical-headroom=158688` |
| route latency (ns) | 1000 (100) | [route_latency_1000](../Sensitivity/route_latency_1000) | RESOURCE_VALIDATED | 24.13 | +69% | 17,737,805 | `classical-headroom=158688` |
| route latency (ns) | 3000 (100) | [route_latency_3000](../Sensitivity/route_latency_3000) | RESOURCE_VALIDATED | 48.77 | +243% | 17,737,805 | `classical-headroom=158688` |
| route latency (ns) | 10000 (100) | [route_latency_10000](../Sensitivity/route_latency_10000) | RESOURCE_VALIDATED | 135.01 | +848% | 17,737,805 | `classical-headroom=158688` |
| routing bandwidth (× paper point) | 0.1 (1) | [routing_bandwidth_x0.1](../Sensitivity/routing_bandwidth_x0.1) | RESOURCE_VALIDATED | 18.28 | +28% | 17,737,805 | — |
| routing bandwidth (× paper point) | 0.5 (1) | [routing_bandwidth_x0.5](../Sensitivity/routing_bandwidth_x0.5) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | — |

### (f) QEC clock

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| gate, measure and reset times (× paper point) | 0.5 (rate services scaled with the clock) (1) | [clock_x0.5_scaled](../Sensitivity/clock_x0.5_scaled) | RESOURCE_VALIDATED | 9.52 | -33% | 17,737,805 | — |
| gate, measure and reset times (× paper point) | 0.8 (rate services scaled with the clock) (1) | [clock_x0.8_scaled](../Sensitivity/clock_x0.8_scaled) | RESOURCE_VALIDATED | 14.21 | -0% | 15,205,571 | `classical-headroom=218400` |
| gate, measure and reset times (× paper point) | 1.25 (1) | [clock_x1.25](../Sensitivity/clock_x1.25) | RESOURCE_VALIDATED | 15.61 | +10% | 17,737,805 | — |
| gate, measure and reset times (× paper point) | 1.5 (1) | [clock_x1.5](../Sensitivity/clock_x1.5) | RESOURCE_VALIDATED | 17.07 | +20% | 17,737,805 | — |
| gate, measure and reset times (× paper point) | 2 (1) | [clock_x2](../Sensitivity/clock_x2) | RESOURCE_VALIDATED | 20.20 | +42% | 17,737,805 | — |
| gate, measure and reset times (× paper point) | 3 (1) | [clock_x3](../Sensitivity/clock_x3) | RESOURCE_VALIDATED | 27.14 | +91% | 17,737,805 | — |
| gate, measure and reset times (× paper point) | 4 (1) | [clock_x4](../Sensitivity/clock_x4) | RESOURCE_VALIDATED | 34.16 | +140% | 17,737,805 | — |

## What the measurements show

- **The title machine sits at the knee.** More decoders (14,000 and 20,000) or 1.5× the syndrome bandwidth leave the runtime at 14.23 days: the schedule is not limited there. Below the paper point the runtime climbs steeply to the floors: 9,800 decoders give 23.44 days and 143 lanes 23.72 days (+65%), against floors of 9,623 decoders and 139.5 lanes.

- **The Pauli-frame update is a hidden parameter with a strong effect.** 400 ns instead of 40 ns gives 23.22 days (+63%); 10 ns gives 13.49 days. The paper states no frame-update latency.

- **Decode latency matters little below the 10-round window** (1 µs: 13.19 d; 10.5 µs: 14.29 d); beyond the window each block needs more decoders, and with them added 20 µs gives 15.42 days.

- **Magic-state supply.** Faster factories help a little (13.5 µs: 12.52 d), slower ones and fewer factories hurt more (270 µs: 17.12 d; 7 factories: 18.38 d).

- **The QEC clock.** Slower gates cost almost proportionally at large factors (4×: 34.16 d); a 0.8× clock with every rate service scaled with it gains nothing (14.21 d): the schedule is limited by services, not by the cycle time.

- **Routing is non-monotone, and that is the compiler's.** 1 ns routes take 44.22 days, 10 ns 16.55, 30 ns 13.92, 100 ns 14.23, 300 ns 16.08 and 1 µs 24.13. The routing charge of pipelined loops sums trip peaks (gap-study item U12, the compiler lane's): a shorter route lets more trips overlap and be charged together. The VM validates these schedules; they are not optimal ones.

## Compiler limitations found by the sweep

- **The VM could not walk the record recipe's inverse QFT** (structure limit at 34 GB); `distance-loops` and `call-ranges` fix the form, and needed the K6 fix F81 (`5d5a84ae`) to compile.

- **Plans above the machine.** Near a capacity the compiler's plan can exceed the machine by the VM's count (its root precheck says so as an upper bound); one headroom step fixed most such points.

- **`gePrepareRunways`'s derived contract does not respond to headroom past a point.** On four machines the VM's reservation, the background maintenance plus that contract (the compiler's root precheck names both), stays above the machine by a residual that more headroom does not shrink: 448 bits/µs at 161 lanes (2,278,640 + 13,821,808), 43,936 bits/µs at 170 lanes (3,222,128 + 13,821,808), 55 decoders at 30 µs decode latency (2,838 + 28,479 of 31,262) and 36 decoders at 50 µs (2,819 + 47,465 of 50,248). The points keep the VM's refusal. (Commit 13b39d0b named `gExpAllMeasure`; the precheck names `gePrepareRunways`.)

- **Routing non-monotonicity** (above).

## Reproduce

A point's folder holds everything to check it: `point_folder verify Resource/Sensitivity/<point> --root=. --rerun=<resource_vm>` runs the VM again on its listing and machine. To compile a point again: `qec_sys_staged GE2021.qec --machine <point>/GE2021.machine --maintenance background --point Resource/Inputs/RuntimeGap/execution.inputs --opt <the options in its compile.report.json>`.

## Still running (14 points)

`d_fact_2`, `e_reset_1000`, `a_decbw_2912`, `c_frame_1000`, `d_fact_4`, `e_ancbw_x0.8`, `a_decbw_7280`, `e_ancbw_x0.9`, `d_fact_21`, `e_pargates_x0.76`, `d_fact_42`, `e_pargates_x0.8`, `d_fact_56`, `e_pargates_x0.9`
