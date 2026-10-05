| run | machine written | compiler binary | .qec input (stdout.log) | machine diff vs cx_buffered.machine | header machine == cx.machine | kernel s | lookup s | unlookup s | adder s | status |
|---|---|---|---|---|---|---|---|---|---|---|
| all_base | 09-27 09:31 | qecsys_cx14.exe (inferred: newest binary at start time) | kall/cx.qec | none | yes | 905.5 | 874 | 16.86 | 14.39 | exit=0, 3489 s |
| all_exact | 09-27 11:14 | qecsys_cx15.exe (inferred: newest binary at start time) | kall/cx.qec | none | yes | 905.5 | 874 | 16.86 | 14.39 | exit=0, 3830 s |
| allu_base | 09-27 10:01 | qecsys_cx14.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 3082 s ; no .sysprog |
| base | 09-27 08:02 | qecsys_cx14 (sweep.sh default) | k0/cx.qec | none | yes | 1338 | 1270 | 53.71 | 14.39 | exit=0, 4015 s |
| cp33_b | 09-27 20:21 | qecsys_cx33 (run_cp33.sh) | vmt/cpb/cp.qec | none | yes | 2.791e+01 d | - | - | - | exit=0, 1013 s |
| cp33_base | 09-27 20:55 | qecsys_cx33 (run_cp33.sh) | vmt/cp/cp.qec | none | yes | 4.489e+01 d | - | - | - | exit=0, 995 s |
| cp33_tw | 09-27 20:38 | qecsys_cx33 (run_cp33.sh) | vmt/cpt/cp.qec | none | yes | 3.446e+01 d | - | - | - | exit=0, 993 s |
| cp_honest | 09-27 18:48 | qecsys_cx30.exe (inferred: newest binary at start time) | vmt/cp/cp.qec | none | yes | 3.622e+01 d | - | - | - | exit=0, 985 s |
| cp_new | 09-27 17:12 | qecsys_cx29.exe (inferred: newest binary at start time) | vmt/cp/cp.qec | none | yes | 2.486e+01 d | - | - | - | exit=0, 1070 s |
| cp_old | 09-27 17:12 | qecsys_cx29.exe (inferred: newest binary at start time) | vmt/cp/cp.qec | none | yes | 1.441e+03 d | - | - | - | exit=0, 340 s |
| cp_tw | 09-27 18:48 | qecsys_cx30.exe (inferred: newest binary at start time) | vmt/cpt/cp.qec | none | yes | 2.739e+01 d | - | - | - | exit=0, 983 s |
| dec10ms | 09-27 08:11 | qecsys_cx14 (sweep.sh default) | k0/cx.qec | decoder_latency_ns: 1000000 ns -> 10000000 ns | yes | 1735 | 1638 | 76.84 | 19.17 | no exit line |
| g28_all | 09-27 16:34 | qecsys_cx28.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 442.2 | 416.8 | 13.1 | 12.11 | exit=0, 2022 s |
| g28_fr | 09-27 16:34 | qecsys_cx28.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 442.2 | 416.8 | 13.1 | 12.11 | exit=0, 2115 s |
| g28_pf | 09-27 16:34 | qecsys_cx28.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 551.4 | 520.1 | 16.66 | 14.39 | exit=0, 2054 s |
| g29_all | 09-27 17:12 | qecsys_cx29.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 415.4 | 389.9 | 13.1 | 12.11 | exit=0, 1214 s |
| g30_base | 09-27 18:24 | qecsys_cx30.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 545.5 | 504.6 | - | 21.76 | exit=0, 1276 s |
| g30_tw | 09-27 18:24 | qecsys_cx30.exe (inferred: newest binary at start time) | kt/cx.qec | none | yes | 444.4 | 415.5 | 14.4 | 14.26 | exit=0, 1260 s |
| g31_b | 09-27 19:43 | qecsys_cx31.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 6 s ; no .sysprog |
| g31_base | 09-27 19:43 | qecsys_cx31 (GAP_LEDGER) | kg/cx.qec | none | yes | 656.9 | 606 | - | 26.94 | exit=0, 1452 s |
| g31_tw | 09-27 19:43 | qecsys_cx31.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=143, 574 s ; no .sysprog |
| g33_b | 09-27 19:53 | qecsys_cx33 (GAP_LEDGER) | kb/cx.qec | none | yes | 462.3 | 434.5 | 14.99 | 12.52 | exit=0, 1360 s |
| g33_tw | 09-27 19:53 | qecsys_cx33 (GAP_LEDGER) | kt/cx.qec | none | yes | 537.3 | 500.6 | 18.36 | 18.08 | exit=0, 1315 s |
| g35_bser | 09-27 21:27 | qecsys_cx35.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 6792 | - | - | 5994 | exit=0, 2207 s |
| g36_b_u2 | 09-28 03:02 | qecsys_cx36 (run_seq2.sh) | (no "Compiled" line) | none | n/a | - | - | - | - | no exit line ; no .sysprog |
| g36_b_u8 | 09-28 01:01 | qecsys_cx36 (run_seq.sh) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=124, 7201 s ; no .sysprog |
| g37_b_u8 | 09-28 03:04 | qecsys_cx37 (run_seq3.sh) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 7030 s ; no .sysprog |
| g_all2 | 09-27 14:07 | qecsys_cx18.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 730.6 | 699 | 16.86 | 14.39 | exit=0, 4269 s |
| g_all4 | 09-27 14:18 | qecsys_cx21.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 524.8 | 493.2 | 16.86 | 14.39 | exit=0, 4125 s |
| g_base | 09-27 13:28 | qecsys_cx16.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 905.5 | 874 | 16.86 | 14.39 | exit=0, 2660 s |
| g_fan | 09-27 13:28 | qecsys_cx16.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 730.6 | 699 | 16.86 | 14.39 | exit=0, 2414 s |
| g_fanpf | 09-27 13:30 | qecsys_cx17.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 259 s ; no .sysprog |
| g_fc | 09-27 14:17 | qecsys_cx21.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 524.8 | 493.2 | 16.86 | 14.39 | exit=0, 3659 s |
| g_mk | 09-27 16:07 | qecsys_cx27.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 415.4 | 389.9 | 13.1 | 12.11 | exit=0, 1601 s |
| g_pfdbg | 09-27 14:11 | qecsys_cx19.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 337 s ; no .sysprog |
| g_pfr | 09-27 15:30 | qecsys_cx26.exe (inferred: newest binary at start time) | kg/cx.qec | none | yes | 524.8 | 493.2 | 16.86 | 14.39 | exit=0, 1792 s |
| pbc2_b1 | 09-29 13:12 | qecsys_cx37.exe (inferred: newest binary at start time) | ../../pbc/kbp2/cx.qec | none | yes | 462.4 | 434.5 | 15.16 | 12.52 | exit=0, 1731 s |
| pbc_b1 | 09-29 11:39 | qecsys_cx37.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | no exit line ; no .sysprog |
| pbcx_b1 | 09-29 12:51 | qecsys_cx37.exe (inferred: newest binary at start time) | ../../pbc/kbx/cx.qec | none | yes | 496.8 | 468.9 | 14.99 | 12.52 | exit=0, 1725 s |
| pk10_m12 | 09-29 19:20 | qecsys_pbc8.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=124, 7200 s ; no .sysprog |
| pk11_m12 | 09-29 20:25 | qecsys_pbc9.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | no exit line ; no .sysprog |
| pk12_m12 | 09-29 20:26 | qecsys_pbc9.exe (inferred: newest binary at start time) | ../../pbc/km12/cx.qec | none | yes | 325.5 | 297.6 | 14.99 | 12.52 | exit=0, 4445 s |
| pk13_m12f | 09-29 22:56 | qecsys_pbc10 (GAP_LEDGER s2) | ../../pbc/km12/cx.qec | none | yes | 263.6 | 239.1 | 13.75 | 10.46 | exit=0, 2709 s |
| pk14_m124 | 09-30 00:41 | qecsys_pbc11.exe (inferred: newest binary at start time) | ../../pbc/km124/cx.qec | none | yes | 3.758e+03 d | 3.758e+03 d | 13.75 | 10.46 | exit=0, 592 s |
| pk15_m124 | 09-30 00:55 | qecsys_pbc12.exe (inferred: newest binary at start time) | ../../pbc/km124/cx.qec | none | yes | 3.672e+00 d | 3.672e+00 d | 13.75 | 10.46 | exit=0, 599 s |
| pk16_m1234 | 09-30 01:13 | qecsys_pbc15.exe (inferred: newest binary at start time) | ../../pbc/km1234/cx.qec | none | yes | 290 | 265.5 | 13.75 | 10.46 | exit=0, 7425 s |
| pk16_m124 | 09-30 01:10 | qecsys_pbc14.exe (inferred: newest binary at start time) | ../../pbc/km124b/cx.qec | none | yes | 234.3 | 209.8 | 13.75 | 10.46 | exit=0, 4531 s |
| pk17_m1234 | 09-30 03:38 | qecsys_pbc17 (PBC doc s16) | ../../pbc/km1234b/cx.qec | frame_update_ns: None -> 1000 ns | yes | 193.2 | 168.7 | 13.75 | 10.46 | exit=0, 5756 s |
| pk17_m124 | 09-30 02:49 | qecsys_pbc17 (GAP_LEDGER s2) | ../../pbc/km124b/cx.qec | frame_update_ns: None -> 1000 ns | yes | 234.3 | 209.8 | 13.75 | 10.46 | exit=0, 4244 s |
| pk18_m1234 | 09-30 09:53 | qecsys_pbc18.exe (inferred: newest binary at start time) | ../../pbc/km1234b/cx.qec | frame_update_ns: None -> 1000 ns | yes | 192.7 | 168.2 | 13.75 | 10.46 | exit=0, 5315 s |
| pk19_m12 | 09-30 14:39 | qecsys_pbc19 (PBC doc s16k) | ../../pbc/km12/cx.qec | frame_update_ns: None -> 1000 ns | yes | 263.4 | 239.1 | 13.38 | 10.64 | exit=0, 4344 s |
| pk19_m1234 | 09-30 14:37 | qecsys_pbc19 (PBC doc s16k) | ../../pbc/km1234c/cx.qec | frame_update_ns: None -> 1000 ns | yes | 186.9 | 162.6 | 13.38 | 10.64 | exit=0, 9775 s |
| pk19_m124 | 09-30 14:37 | qecsys_pbc19 (PBC doc s16k) | ../../pbc/km124c/cx.qec | frame_update_ns: None -> 1000 ns | yes | 228.4 | 204.1 | 13.38 | 10.64 | exit=0, 6843 s |
| pk20_m1234 | 10-01 06:00 | qecsys_pbc20 (Resource/System/README) | ../../pbc/km1234c/cx.qec | frame_update_ns: None -> 1000 ns | yes | 186.9 | 162.6 | 13.38 | 10.64 | exit=0, 5099 s |
| pk20_m124 | 10-01 06:00 | qecsys_pbc20.exe (inferred: newest binary at start time) | ../../pbc/km124c/cx.qec | frame_update_ns: None -> 1000 ns | yes | 228.4 | 204.1 | 13.38 | 10.64 | exit=0, 3939 s |
| pk2_base | 09-29 14:25 | qecsys_pbc1d.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 462.3 | 434.5 | 14.99 | 12.52 | exit=0, 1980 s |
| pk2_m1 | 09-29 14:25 | qecsys_pbc1d.exe (inferred: newest binary at start time) | ../../pbc/kbx/cx.qec | none | yes | 496.8 | 468.9 | 14.99 | 12.52 | exit=0, 1898 s |
| pk3_m1 | 09-29 15:04 | qecsys_pbc2.exe (inferred: newest binary at start time) | ../../pbc/kbx/cx.qec | none | yes | 427.2 | 399.3 | 14.99 | 12.52 | exit=0, 1736 s |
| pk3_m2 | 09-29 15:05 | qecsys_pbc2.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 772 s ; no .sysprog |
| pk4_base | 09-29 15:34 | qecsys_pbc3.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 1054 s ; no .sysprog |
| pk4_m2 | 09-29 15:29 | qecsys_pbc3.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 890 s ; no .sysprog |
| pk5_base | 09-29 15:55 | qecsys_pbc4.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 462.3 | 434.5 | 14.99 | 12.52 | exit=0, 1512 s |
| pk5_m2 | 09-29 15:45 | qecsys_pbc4.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 873 s ; no .sysprog |
| pk6_m2 | 09-29 16:01 | qecsys_pbc5.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=1, 754 s ; no .sysprog |
| pk7_m2 | 09-29 16:15 | qecsys_pbc6.exe (inferred: newest binary at start time) | ../../pbc/km2/cx.qec | none | yes | 568.8 | 541 | 14.99 | 12.52 | exit=0, 1387 s |
| pk8_base | 09-29 16:42 | qecsys_pbc7.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 400.5 | 372.7 | 14.99 | 12.52 | exit=0, 1333 s |
| pk8_m1 | 09-29 17:14 | qecsys_pbc7.exe (inferred: newest binary at start time) | ../../pbc/kbx/cx.qec | none | yes | 365.4 | 337.6 | 14.99 | 12.52 | exit=0, 1497 s |
| pk8_m2 | 09-29 16:42 | qecsys_pbc7.exe (inferred: newest binary at start time) | ../../pbc/km2/cx.qec | none | yes | 402 | 374.2 | 14.99 | 12.52 | exit=0, 1810 s |
| pk9_base | 09-29 17:16 | qecsys_pbc8.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 400.5 | 372.7 | 14.99 | 12.52 | exit=0, 1509 s |
| pk9_m2 | 09-29 17:16 | qecsys_pbc8.exe (inferred: newest binary at start time) | ../../pbc/km2/cx.qec | none | yes | 376.2 | 348.4 | 14.99 | 12.52 | exit=0, 1817 s |
| pk_base | 09-29 13:39 | qecsys_pbc1.exe (inferred: newest binary at start time) | kb/cx.qec | none | yes | 462.3 | 434.5 | 14.99 | 12.52 | exit=0, 1933 s |
| pk_m1 | 09-29 13:39 | qecsys_pbc1.exe (inferred: newest binary at start time) | ../../pbc/kbx/cx.qec | none | yes | 496.8 | 468.9 | 14.99 | 12.52 | exit=0, 1968 s |
| pk_s1 | 09-29 13:39 | qecsys_pbc1.exe (inferred: newest binary at start time) | ../../pbc/kbp2/cx.qec | none | yes | 462.4 | 434.5 | 15.16 | 12.52 | exit=0, 1982 s |
| pl_base | 09-27 08:52 | qecsys_cx14.exe (inferred: newest binary at start time) | kpl/cx.qec | none | yes | 942.4 | 874 | 53.71 | 14.39 | no exit line |
| route100us | 09-27 08:11 | qecsys_cx14 (sweep.sh default) | k0/cx.qec | route_latency_ns: 1000 ns -> 100000 ns | yes | 1348 | 1279 | 53.85 | 14.41 | no exit line |
| tq10 | 09-27 18:49 | qecsys_cx30.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=143, 3174 s ; no .sysprog |
| tq12_b | 09-28 05:01 | qecsys_cx36/37 (run_seq*.sh) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 12192 s ; no .sysprog |
| tq2 | 09-27 14:35 | qecsys_cx24.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=143, 2907 s ; no .sysprog |
| tq3 | 09-27 15:24 | qecsys_cx25.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 3292 s ; no .sysprog |
| tq4 | 09-27 15:24 | qecsys_cx25.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 2450 s ; no .sysprog |
| tq5 | 09-27 15:31 | qecsys_cx26.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 2039 s ; no .sysprog |
| tq6 | 09-27 16:07 | qecsys_cx27.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 2836 s ; no .sysprog |
| tq7 | 09-27 16:19 | qecsys_cx27.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 2109 s ; no .sysprog |
| tq8 | 09-27 16:21 | qecsys_cx28.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 3068 s ; no .sysprog |
| tq9 | 09-27 17:12 | qecsys_cx29.exe (inferred: newest binary at start time) | (no "Compiled" line) | none | n/a | - | - | - | - | exit=127, 5797 s ; no .sysprog |
