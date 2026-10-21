# GE2021: sensitivity of the audited runtime to the machine (2026-10-15)

[Paper point](PaperPoint) · [Machine points](../Sensitivity/README.md) · [Data](SENSITIVITY_2026_10_15.json) · [Resource guide](../README.md)

## Summary

The listing of record runs **14.23 days** on the machine behind the paper's title estimate (19,248,768 qubits, peak 17,737,805). Each machine point below changes one service of that machine and is compiled and walked again: **69 points are validated by the independent VM** (in every one its runtime bound equals the compiler's: 69 of 69); 4 keep the VM's refusal (a residual above the machine that re-planning does not remove); 3 are below a floor where no schedule exists; 1 has no admissible re-plan.

These are measured schedules of one compiler (upper bounds on what the machine needs; a better scheduler could do better). The panels below follow the six service axes of the ResourceVC sensitivity figure. The JSON's `baseline`, `groups` and `axes` are the figure data in the Gidney 2025 study's format; `Resource/Tools/Sensitivity/plot_atlas.py` draws from them the atlas and the two SI tables (`formalrv_ge21_sensitivity_*`).

![GE2021 runtime against each service](SENSITIVITY_2026_10_15.png)

## Method

- **Program and recipe.** `GE2021.qec` compiled by the staged compiler at 5d5a84ae with the paper point's 25 options (`scripts/regenerate_paper_listings.py`, GE2021 entry). One service of `paper_title.machine` changed per point.

- **Verdict.** The resource VM (`ftq_vm/ocaml`, default mode, `--json --validate-resources --require-specs`) walks each listing on its own machine. A point counts only when the VM validates it.

- **Re-planning.** When the VM refuses a plan with `CAPACITY_NOT_ADMITTED` (a reservation above the machine), the point is compiled again with `<service>-headroom=K`, K the excess the VM reported; the scheduler holds K units back and the listing keeps the machine. Re-planning stops when the excess does not shrink, and the VM's refusal is kept.

- **Floors.** Background maintenance of the 9,493 idle `d = 27` blocks (1,075 ns rounds, a 10-round decode window) needs 9,493 decoders, 13,821,808 bits/µs of syndrome bandwidth, 27,643,616 ancilla qubits/µs and 6,683,072 gates in flight; with the largest single operation on top (130 decoders, 132,496 bits/µs) no schedule exists below about 9,623 decoders or 139.5 lanes. A refused machine keeps a folder with the compiler's `REFUSED` record (`qec_sys_staged --report` at 033ebb09, which adds only that record to 5d5a84ae: the refusal and the md5 of the machine and the inputs) and no listing.

## Results by panel

### (a) decoder pool

| axis | value (paper point) | point | verdict | runtime (days) | vs paper point | peak qubits | re-plan |
|---|---|---|---|---|---|---|---|
| bits/µs per decoder | 1456 (728) | [decoder_bandwidth_1456](../Sensitivity/decoder_bandwidth_1456) | RESOURCE_VALIDATED | 12.94 | -9% | 17,737,805 | — |
| bits/µs per decoder | 2912 (728) | [decoder_bandwidth_2912](../Sensitivity/decoder_bandwidth_2912) | RESOURCE_VALIDATED | 12.13 | -15% | 17,737,805 | `classical-headroom=184790` |
| bits/µs per decoder | 7280 (728) | [decoder_bandwidth_7280](../Sensitivity/decoder_bandwidth_7280) | RESOURCE_VALIDATED | 12.06 | -15% | 17,737,805 | `classical-headroom=184790` |
| decoders | 9493 (12276) | [decoders_9493](../Sensitivity/decoders_9493) | compile refused: one operation demands 91 of decoders, above the machine's 0 | — | — | — | — |
| decoders | 9600 (12276) | [decoders_9600](../Sensitivity/decoders_9600) | compile refused: one operation demands 130 of decoders, above the machine's 107 | — | — | — | — |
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
| classical bandwidth (100 Gbit/s lanes) | 139.0 (178.7) | [classical_bandwidth_13900000](../Sensitivity/classical_bandwidth_13900000) | compile refused: one operation demands 132496 of classical_data_bandwidth, above the machine's 78192 | — | — | — | — |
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
| Pauli-frame update (ns) | 1000 (40) | [frame_update_1000](../Sensitivity/frame_update_1000) | RESOURCE_VALIDATED | 38.20 | +168% | 17,737,805 | — |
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
| factories (135 µs each) | 2 (28) | [factories_2](../Sensitivity/factories_2) | RESOURCE_VALIDATED | 21.75 | +53% | 15,351,367 | — |
| factories (135 µs each) | 4 (28) | [factories_4](../Sensitivity/factories_4) | RESOURCE_VALIDATED | 20.82 | +46% | 15,351,367 | — |
| factories (135 µs each) | 7 (28) | [factories_7](../Sensitivity/factories_7) | RESOURCE_VALIDATED | 18.38 | +29% | 15,351,367 | — |
| factories (135 µs each) | 14 (28) | [factories_14](../Sensitivity/factories_14) | RESOURCE_VALIDATED | 14.91 | +5% | 15,657,397 | — |
| factories (135 µs each) | 21 (28) | [factories_21](../Sensitivity/factories_21) | RESOURCE_VALIDATED | 14.39 | +1% | 16,869,693 | — |
| factories (135 µs each) | 42 (28) | [factories_42](../Sensitivity/factories_42) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | `decoder-headroom=74` |
| factories (135 µs each) | 56 (28) | [factories_56](../Sensitivity/factories_56) | RESOURCE_VALIDATED | 14.23 | +0% | 17,737,805 | `decoder-headroom=74` |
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
| ancilla bandwidth (× paper point) | 0.8 (1) | [ancilla_bandwidth_x0.8](../Sensitivity/ancilla_bandwidth_x0.8) | RESOURCE_VALIDATED | 15.89 | +12% | 17,737,805 | `ancilla-headroom=306342` |
| ancilla bandwidth (× paper point) | 0.9 (1) | [ancilla_bandwidth_x0.9](../Sensitivity/ancilla_bandwidth_x0.9) | RESOURCE_VALIDATED | 14.57 | +2% | 17,737,805 | `ancilla-headroom=368659` |
| gates in flight (× paper point) | 0.76 (1) | [gates_in_flight_x0.76](../Sensitivity/gates_in_flight_x0.76) | VM refused, re-plan refused by the compiler: first plan: VM `max_parallel_gates: reservation 6827392 exceeds limit 6792065`; re-plan with {'gate-headroom': 35327}: compiler one operation demands 94640 of max_parallel_gates, above the machine's 73666 | — | — | — | `gate-headroom=35327` |
| gates in flight (× paper point) | 0.8 (1) | [gates_in_flight_x0.8](../Sensitivity/gates_in_flight_x0.8) | RESOURCE_VALIDATED | 21.91 | +54% | 14,516,087 | `gate-headroom=89268` |
| gates in flight (× paper point) | 0.9 (1) | [gates_in_flight_x0.9](../Sensitivity/gates_in_flight_x0.9) | RESOURCE_VALIDATED | 14.84 | +4% | 16,435,637 | `gate-headroom=89373` |
| reset (ns) | 500 (250) | [reset_500](../Sensitivity/reset_500) | RESOURCE_VALIDATED | 15.14 | +6% | 17,737,805 | — |
| reset (ns) | 1000 (250) | [reset_1000](../Sensitivity/reset_1000) | RESOURCE_VALIDATED | 16.96 | +19% | 17,737,805 | — |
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

- **The title machine sits at the knee of every capacity.** More of any capacity buys nothing: 14,000 to 24,552 decoders, 1.5× to 4× the syndrome bandwidth and 42 or 56 factories all stay at 14.23 days. Less climbs steeply to the floors: 9,800 decoders give 23.44 days and 143 lanes 23.72 days (+65%), gates in flight ×0.8 21.91 days, ancilla bandwidth ×0.8 15.89 days; below 9,623 decoders, 139.5 lanes or gates in flight ×0.76 this compiler has no admissible schedule.

- **Faster decoders help where more decoders do not.** 2×, 4× and 10× the bits/µs of one decoder give 12.94, 12.13 and 12.06 days (−9% to −15%).

- **The Pauli-frame update is a hidden parameter with a strong effect.** 10, 20, 40, 80, 160, 400 and 1,000 ns give 13.49, 13.74, 14.23, 15.23, 17.23, 23.22 and 38.20 days. The paper states no frame-update latency.

- **Decode latency matters little below the 10-round window** (1, 2, 5 and 10.5 µs: 13.19, 13.30, 13.64 and 14.29 days); beyond the window each block needs more decoders, and with them added 20 µs gives 15.42 days and 100 µs 28.00 days (30 and 50 µs are VM refusals, below).

- **Magic-state supply.** Factory latency 13.5 µs to 1.35 ms with 28 factories: 12.52 to 40.23 days, about linear above 200 µs; factory count 1, 2, 4, 7, 14, 21 and 28 at 135 µs: 27.64, 21.75, 20.82, 18.38, 14.91, 14.39 and 14.23 days.

- **The QEC clock.** Slower gates, measurements and resets cost almost proportionally at large factors (×1.25 to ×4: 15.61 to 34.16 days). A faster clock gains only when every rate service is scaled with it: ×0.8 gives 14.21 days, ×0.5 with doubled rate services 9.52 days. Slower resets alone: 500 ns 15.14 days, 1 µs 16.96 days.

- **Routing is non-monotone, and that is the compiler's.** 1, 3, 10, 30, 100, 300 ns and 1, 3, 10 µs routes take 44.22, 23.54, 16.55, 13.92, 14.23, 16.08, 24.13, 48.77 and 135.01 days; routing bandwidth ×0.1 gives 18.28 days. The routing charge of pipelined loops sums trip peaks (gap-study item U12, the compiler lane's): a shorter route lets more trips overlap and be charged together. The VM validates these schedules; they are not optimal ones.

## Compiler limitations found by the sweep

- **The VM could not walk the record recipe's inverse QFT** (structure limit at 34 GB); `distance-loops` and `call-ranges` fix the form, and needed the K6 fix F81 (`5d5a84ae`) to compile.

- **Plans above the machine.** Near a capacity the compiler's plan can exceed the machine by the VM's count (its root precheck says so as an upper bound); one headroom step fixed most such points.

- **`gePrepareRunways`'s derived contract does not respond to headroom past a point.** On four machines the VM's reservation, the background maintenance plus that contract (the compiler's root precheck names both), stays above the machine by a residual that more headroom does not shrink: 448 bits/µs at 161 lanes (2,278,640 + 13,821,808), 43,936 bits/µs at 170 lanes (3,222,128 + 13,821,808), 55 decoders at 30 µs decode latency (2,838 + 28,479 of 31,262) and 36 decoders at 50 µs (2,819 + 47,465 of 50,248). The points keep the VM's refusal. (Commit 13b39d0b named `gExpAllMeasure`; the precheck names `gePrepareRunways`.)

  *Why headroom does not help.* The contract's classical bandwidth is a whole number of maintained `d = 27` blocks at 1,456 bits/µs each: 2,584 blocks (3,762,304) wherever bandwidth is plentiful, 2,213 blocks (3,222,128) at 170 lanes, 1,565 (2,278,640) at 161 lanes. `derive-contracts` (sysc.ml, C1 `services`) adds the maintenance of the patches a gadget holds at once (`printed_patch_peaks` × the block load) to P6's printed peak after scheduling. P6 itself places that maintenance only in a pipelined loop's trips, and the planning margin (`Sysc_schedule.capacity_of`) only lowers what P6 plans with. So no margin changes how many runway patches are held at once, and the VM, which charges the contract on top of the background maintenance, refuses by the same residual on every re-plan (170 lanes: 17,043,936 at headroom 0, 43,936, 87,872 and 131,808). A fix belongs to the compiler lane: charge the held patches' maintenance in the gadget's plan (so the margin bounds them), or have C6 check the derived contract plus the reserve against the machine and re-plan with fewer patches held.

- **Refused compiles had no record.** `qec_sys_staged --report` wrote only on success, so a machine below a floor could not become a point folder. Fixed in 033ebb09 (test `staged_refusal_report`); the four refused machines now have folders.

- **Routing non-monotonicity** (above).

## Reproduce

A point's folder holds everything to check it: `point_folder verify Resource/Sensitivity/<point> --root=. --rerun=<resource_vm>` runs the VM again on its listing and machine. To compile a point again: `qec_sys_staged GE2021.qec --machine <point>/GE2021.machine --maintenance background --point Resource/Inputs/RuntimeGap/execution.inputs --opt <the options in its compile.report.json>`. A refused point's record names no options: they are the paper point's 25 (`scripts/regenerate_paper_listings.py`), plus the `gate-headroom=35327` of the re-plan at gates in flight ×0.76. The atlas and SI tables: `python Resource/Tools/Sensitivity/plot_atlas.py` (reads this folder's JSON).
