# GE2021 machine-parameter sensitivity: the machine points

Each folder is one machine point of the sweep behind the ResourceVC sensitivity figure (six service axes): the machine before the standard (`Resource/Inputs/RuntimeGap/paper_title.machine`, 14.23 days on its listing `a91094b0`) with one service changed. The [paper point](../Reports/PaperPoint) holds the machine of the seven-audit standard (`Resource/Inputs/Standard/GE2021.machine`, 14.17 days), which differs from that base in `decoder_latency_ns` only (10,000 → 9,450 ns). A folder holds the point's machine (`GE2021.machine`), the reference to the execution inputs, the compiler's report and the independent VM's verdict (default mode, `--json --validate-resources --require-specs`); a machine the compiler refuses keeps only the machine, the inputs reference and the compiler's `REFUSED` record (`qec_sys_staged --report`: the refusal and the md5 of the machine and the inputs). Installed and checked by `point_folder install` (ftq_vm/ocaml/points). The points are compact: their listings (`GE2021.sysprog/`, 660 MB) were removed on 2026-10-26 and are in git at `e4d8062db`; `point_folder verify DIR --root=.` checks each verdict against the report's `listing_md5`, and running the VM again needs the listing, from git or compiled again as below.

Every listing is compiled by the staged compiler at 5d5a84ae from `GE2021.qec` with the paper point's 25 options. Where the VM refused the first plan with `CAPACITY_NOT_ADMITTED` (a reservation above the machine), the point was compiled again with the compiler's `<service>-headroom=K` option, K the excess the VM reported (Sysc_schedule.headroom: K units of the service are held back from what the scheduler plans with; the listing keeps the machine). Re-planning stops when the excess does not shrink; the point then keeps the VM's refusal. A refused compile's record is written by the same compiler at 033ebb09, which adds only that record (`--report` on a refusal).

| panel | point | verdict | change from the paper point | runtime (days, VM) | peak qubits (VM) | re-plan | note |
|---|---|---|---|---|---|---|---|
| — | PaperPoint | RESOURCE_VALIDATED | `decoder_latency_ns` 9,450 (the standard) | 14.17 | 17,737,805 | — | `Resource/Reports/PaperPoint`; the rows below vary `paper_title.machine` (14.23 days) |
| (a) decoder pool | decoder_bandwidth_1456 | RESOURCE_VALIDATED | `decoder_bandwidth` 1,456 | 12.94 | 17,737,805 | — |  |
| (a) decoder pool | decoder_bandwidth_2912 | RESOURCE_VALIDATED | `decoder_bandwidth` 2,912 | 12.13 | 17,737,805 | `classical-headroom=184790` |  |
| (a) decoder pool | decoder_bandwidth_7280 | RESOURCE_VALIDATED | `decoder_bandwidth` 7,280 | 12.06 | 17,737,805 | `classical-headroom=184790` |  |
| (a) decoder pool | decoders_10000 | RESOURCE_VALIDATED | `decoders` 10,000 | 21.95 | 15,351,367 | `decoder-headroom=63` |  |
| (a) decoder pool | decoders_10500 | RESOURCE_VALIDATED | `decoders` 10,500 | 18.09 | 15,351,367 | `decoder-headroom=125` |  |
| (a) decoder pool | decoders_11000 | RESOURCE_VALIDATED | `decoders` 11,000 | 15.00 | 16,001,581 | `decoder-headroom=127` |  |
| (a) decoder pool | decoders_11500 | RESOURCE_VALIDATED | `decoders` 11,500 | 14.75 | 16,435,637 | `decoder-headroom=127` |  |
| (a) decoder pool | decoders_14000 | RESOURCE_VALIDATED | `decoders` 14,000 | 14.23 | 17,737,805 | — |  |
| (a) decoder pool | decoders_16000 | RESOURCE_VALIDATED | `decoders` 16,000 | 14.23 | 17,737,805 | — |  |
| (a) decoder pool | decoders_20000 | RESOURCE_VALIDATED | `decoders` 20,000 | 14.23 | 17,737,805 | — |  |
| (a) decoder pool | decoders_24552 | RESOURCE_VALIDATED | `decoders` 24,552 | 14.23 | 17,737,805 | — |  |
| (a) decoder pool | decoders_9493 | REFUSED | `decoders` 9,493 | — | — | — | one operation demands 91 of decoders, above the machine's 0 |
| (a) decoder pool | decoders_9600 | REFUSED | `decoders` 9,600 | — | — | — | one operation demands 130 of decoders, above the machine's 107 |
| (a) decoder pool | decoders_9800 | RESOURCE_VALIDATED | `decoders` 9,800 | 23.44 | 15,351,367 | `decoder-headroom=38` |  |
| (b) syndrome transport | classical_bandwidth_13900000 | REFUSED | `classical_data_bandwidth` 13,900,000 | — | — | — | one operation demands 132496 of classical_data_bandwidth, above the machine's 78192 |
| (b) syndrome transport | classical_bandwidth_14300000 | RESOURCE_VALIDATED | `classical_data_bandwidth` 14,300,000 | 23.72 | 14,290,629 | `classical-headroom=46300` |  |
| (b) syndrome transport | classical_bandwidth_15200000 | RESOURCE_VALIDATED | `classical_data_bandwidth` 15,200,000 | 18.50 | 15,133,469 | `classical-headroom=136776` |  |
| (b) syndrome transport | classical_bandwidth_16100000 | ERROR CAPACITY_NOT_ADMITTED | `classical_data_bandwidth` 16,100,000 | — | — | `classical-headroom=184352` | classical_data_bandwidth: reservation 16100448 exceeds limit 16100000 |
| (b) syndrome transport | classical_bandwidth_17000000 | ERROR CAPACITY_NOT_ADMITTED | `classical_data_bandwidth` 17,000,000 | — | — | `classical-headroom=131808` | classical_data_bandwidth: reservation 17043936 exceeds limit 17000000 |
| (b) syndrome transport | classical_bandwidth_26810784 | RESOURCE_VALIDATED | `classical_data_bandwidth` 26,810,784 | 14.23 | 17,737,805 | — |  |
| (b) syndrome transport | classical_bandwidth_35747712 | RESOURCE_VALIDATED | `classical_data_bandwidth` 35,747,712 | 14.23 | 17,737,805 | — |  |
| (b) syndrome transport | classical_bandwidth_71495424 | RESOURCE_VALIDATED | `classical_data_bandwidth` 71,495,424 | 14.23 | 17,737,805 | — |  |
| (c) control response | decode_latency_1000 | RESOURCE_VALIDATED | `decoder_latency_ns` 1,000 | 13.19 | 17,737,805 | — |  |
| (c) control response | decode_latency_100000_decoders_97713 | RESOURCE_VALIDATED | `decoder_latency_ns` 100,000; `decoders` 97,713 | 28.00 | 16,113,921 | `decoder-headroom=1300` |  |
| (c) control response | decode_latency_10500 | RESOURCE_VALIDATED | `decoder_latency_ns` 10,500 | 14.29 | 17,737,805 | — |  |
| (c) control response | decode_latency_2000 | RESOURCE_VALIDATED | `decoder_latency_ns` 2,000 | 13.30 | 17,737,805 | — |  |
| (c) control response | decode_latency_20000_decoders_21769 | RESOURCE_VALIDATED | `decoder_latency_ns` 20,000; `decoders` 21,769 | 15.42 | 17,737,805 | — |  |
| (c) control response | decode_latency_30000_decoders_31262 | ERROR CAPACITY_NOT_ADMITTED | `decoder_latency_ns` 30,000; `decoders` 31,262 | — | — | `decoder-headroom=55` | decoders: reservation 31317 exceeds limit 31262 |
| (c) control response | decode_latency_5000 | RESOURCE_VALIDATED | `decoder_latency_ns` 5,000 | 13.64 | 17,737,805 | — |  |
| (c) control response | decode_latency_50000_decoders_50248 | ERROR CAPACITY_NOT_ADMITTED | `decoder_latency_ns` 50,000; `decoders` 50,248 | — | — | `decoder-headroom=345` | decoders: reservation 50284 exceeds limit 50248 |
| (c) control response | frame_update_10 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 10 | 13.49 | 17,737,805 | `classical-headroom=128992` |  |
| (c) control response | frame_update_1000 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 1,000 | 38.20 | 17,737,805 | — |  |
| (c) control response | frame_update_160 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 160 | 17.23 | 17,737,805 | — |  |
| (c) control response | frame_update_20 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 20 | 13.74 | 17,737,805 | — |  |
| (c) control response | frame_update_400 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 400 | 23.22 | 17,737,805 | — |  |
| (c) control response | frame_update_80 | RESOURCE_VALIDATED | `pauli_frame_update_ns` 80 | 15.23 | 17,737,805 | — |  |
| (d) magic-state service | factories_1 | RESOURCE_VALIDATED | `factories` 1 | 27.64 | 15,351,367 | — |  |
| (d) magic-state service | factories_14 | RESOURCE_VALIDATED | `factories` 14 | 14.91 | 15,657,397 | — |  |
| (d) magic-state service | factories_2 | RESOURCE_VALIDATED | `factories` 2 | 21.75 | 15,351,367 | — |  |
| (d) magic-state service | factories_21 | RESOURCE_VALIDATED | `factories` 21 | 14.39 | 16,869,693 | — |  |
| (d) magic-state service | factories_4 | RESOURCE_VALIDATED | `factories` 4 | 20.82 | 15,351,367 | — |  |
| (d) magic-state service | factories_42 | RESOURCE_VALIDATED | `factories` 42 | 14.23 | 17,737,805 | `decoder-headroom=74` |  |
| (d) magic-state service | factories_56 | RESOURCE_VALIDATED | `factories` 56 | 14.23 | 17,737,805 | `decoder-headroom=74` |  |
| (d) magic-state service | factories_7 | RESOURCE_VALIDATED | `factories` 7 | 18.38 | 15,351,367 | — |  |
| (d) magic-state service | magic_latency_101250 | RESOURCE_VALIDATED | `magic_state_latency_ns` 101,250 | 13.51 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_13500 | RESOURCE_VALIDATED | `magic_state_latency_ns` 13,500 | 12.52 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_1350000 | RESOURCE_VALIDATED | `magic_state_latency_ns` 1,350,000 | 40.23 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_202500 | RESOURCE_VALIDATED | `magic_state_latency_ns` 202,500 | 15.68 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_270000 | RESOURCE_VALIDATED | `magic_state_latency_ns` 270,000 | 17.12 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_33750 | RESOURCE_VALIDATED | `magic_state_latency_ns` 33,750 | 12.69 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_405000 | RESOURCE_VALIDATED | `magic_state_latency_ns` 405,000 | 20.01 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_540000 | RESOURCE_VALIDATED | `magic_state_latency_ns` 540,000 | 22.90 | 17,737,805 | — |  |
| (d) magic-state service | magic_latency_67500 | RESOURCE_VALIDATED | `magic_state_latency_ns` 67,500 | 12.99 | 17,737,805 | — |  |
| (e) routing and reset | ancilla_bandwidth_x0.8 | RESOURCE_VALIDATED | `ancilla_bandwidth` ×0.8 | 15.89 | 17,737,805 | `ancilla-headroom=306342` |  |
| (e) routing and reset | ancilla_bandwidth_x0.9 | RESOURCE_VALIDATED | `ancilla_bandwidth` ×0.9 | 14.57 | 17,737,805 | `ancilla-headroom=368659` |  |
| (e) routing and reset | gates_in_flight_x0.76 | REFUSED | `max_parallel_gates` ×0.76 | — | — | `gate-headroom=35327` | the VM refused the first plan (`max_parallel_gates: reservation 6827392 exceeds limit 6792065`); the re-plan is refused by the compiler: one operation demands 94640 of max_parallel_gates, above the machine's 73666 |
| (e) routing and reset | gates_in_flight_x0.8 | RESOURCE_VALIDATED | `max_parallel_gates` ×0.8 | 21.91 | 14,516,087 | `gate-headroom=89268` |  |
| (e) routing and reset | gates_in_flight_x0.9 | RESOURCE_VALIDATED | `max_parallel_gates` ×0.9 | 14.84 | 16,435,637 | `gate-headroom=89373` |  |
| (e) routing and reset | reset_1000 | RESOURCE_VALIDATED | `reset_ns` 1,000 | 16.96 | 17,737,805 | — |  |
| (e) routing and reset | reset_500 | RESOURCE_VALIDATED | `reset_ns` 500 | 15.14 | 17,737,805 | — |  |
| (e) routing and reset | route_latency_1 | RESOURCE_VALIDATED | `route_latency_ns` 1 | 44.22 | 15,351,367 | — |  |
| (e) routing and reset | route_latency_10 | RESOURCE_VALIDATED | `route_latency_ns` 10 | 16.55 | 17,737,805 | — |  |
| (e) routing and reset | route_latency_1000 | RESOURCE_VALIDATED | `route_latency_ns` 1,000 | 24.13 | 17,737,805 | `classical-headroom=158688` |  |
| (e) routing and reset | route_latency_10000 | RESOURCE_VALIDATED | `route_latency_ns` 10,000 | 135.01 | 17,737,805 | `classical-headroom=158688` |  |
| (e) routing and reset | route_latency_3 | RESOURCE_VALIDATED | `route_latency_ns` 3 | 23.54 | 15,351,367 | — |  |
| (e) routing and reset | route_latency_30 | RESOURCE_VALIDATED | `route_latency_ns` 30 | 13.92 | 17,737,805 | — |  |
| (e) routing and reset | route_latency_300 | RESOURCE_VALIDATED | `route_latency_ns` 300 | 16.08 | 17,737,805 | `classical-headroom=158688` |  |
| (e) routing and reset | route_latency_3000 | RESOURCE_VALIDATED | `route_latency_ns` 3,000 | 48.77 | 17,737,805 | `classical-headroom=158688` |  |
| (e) routing and reset | routing_bandwidth_x0.1 | RESOURCE_VALIDATED | `qubit_routing_bandwidth` ×0.1 | 18.28 | 17,737,805 | — |  |
| (e) routing and reset | routing_bandwidth_x0.5 | RESOURCE_VALIDATED | `qubit_routing_bandwidth` ×0.5 | 14.23 | 17,737,805 | — |  |
| (f) QEC clock | clock_x0.5_scaled | RESOURCE_VALIDATED | gate, measure and reset times ×0.5; `decoder_latency_ns` 5,000; `decoder_bandwidth` 1,456; `classical_data_bandwidth` ×2; `ancilla_bandwidth` ×2 | 9.52 | 17,737,805 | — |  |
| (f) QEC clock | clock_x0.8_scaled | RESOURCE_VALIDATED | gate, measure and reset times ×0.8; `decoder_latency_ns` 8,000; `decoder_bandwidth` 910; `classical_data_bandwidth` ×1.25; `ancilla_bandwidth` ×1.25 | 14.21 | 15,205,571 | `classical-headroom=218400` |  |
| (f) QEC clock | clock_x1.25 | RESOURCE_VALIDATED | gate, measure and reset times ×1.25 | 15.61 | 17,737,805 | — |  |
| (f) QEC clock | clock_x1.5 | RESOURCE_VALIDATED | gate, measure and reset times ×1.5 | 17.07 | 17,737,805 | — |  |
| (f) QEC clock | clock_x2 | RESOURCE_VALIDATED | gate, measure and reset times ×2 | 20.20 | 17,737,805 | — |  |
| (f) QEC clock | clock_x3 | RESOURCE_VALIDATED | gate, measure and reset times ×3 | 27.14 | 17,737,805 | — |  |
| (f) QEC clock | clock_x4 | RESOURCE_VALIDATED | gate, measure and reset times ×4 | 34.16 | 17,737,805 | — |  |

## Refused machines

Below these floors the background maintenance of the 9,493 idle `d = 27` blocks and the largest single operation already exceed the service, so no schedule exists and the compiler refuses before scheduling (the `REFUSED` rows; the refusal names the service left after maintenance). At gates in flight ×0.76 the compiler's first plan was refused by the VM, and holding the excess back leaves less than the largest operation needs, so the re-plan is refused by the compiler.
