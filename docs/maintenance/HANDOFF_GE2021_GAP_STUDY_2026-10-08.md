# Handoff: GE2021 gap and sensitivity study (2026-10-08)

Session formalrv-92 (GE2021 audit). Consolidated on the owner's request: all work stopped and committed so that
a fresh clone can continue it. Nothing is running.

## 1. Where things stand

| Item | State |
|---|---|
| Report | `FormalRV/Audit/GidneyEkera2021/Resource/Reports/GAP_AND_SENSITIVITY_2026_10_02.md` (generated). Every compiled figure is **compiler-checked only**: no VM verdict yet (6 placeholders print "pending"; 2 editor's notes remain, both for after the folder install). |
| Report data | `Resource/Reports/GapStudy_2026_10_08/` (sweep summaries, machines, compile reports, admission, terms, profiles); the table JSON is `Resource/Reports/GAP_AND_SENSITIVITY_SWEEP_2026_10_07.json`. |
| Tools | `Resource/Tools/gap_study/` (README there explains layout and how to regenerate). |
| Program | `GE2021.qppm` is the S-ACCX one (Toffoli window through one `\|AutoCCZ>`, formalrv-53, 3bf99614). `GE2021.qec` regenerated from it (40992724); every instruction count equals the previous `.qec`. |
| `.sysprog` stage | **Not regenerated**: still the 2026-10-04 listing (16.30 d, section-2 machine, md5 c43296e0). It is to be replaced by the paper folder (title machine, `derive-contracts`, machine member), which needs a VM verdict first. Claimed in `docs/codemap/owners.json`. |
| Baseline (upper bound) | Title-estimate machine `Resource/Inputs/RuntimeGap/paper_title.machine`, 23 options: **13.618 d**, 15,657,397 qubits, listing md5 **a65ecc9b** (S-ACCX `.qec`, compiler 8dc620b2; byte-identical to the e9cea870-era compile). |
| Sweep | 48 points: 24 compiled, 23 refused by the compiler (every refusal: the background maintenance of the 9,493 idle blocks alone exceeds a capacity), plus the section-2 machine (13.60 d). |
| VM | Speed-up (per-node timed indices, this session's prototype) installed by formalrv-70 as e19f4c95 (source sha1 9a460e9e); results identical on every gate. |

## 2. Findings the owner accepted (2026-10-08)

- The upper bound (13.62 d) is good enough; "it is not our duty to find the schedule that matches the paper."
- The strong results are the hidden machine requirements and the **schedule-free lower bound** (report 6.5).
  The floor uses only the paper's design and needs no schedule: T >= 3.61 h / x, where x is the fraction of
  the per-round work the machine can do. Thresholds (`floor_thresholds.py`):

  | Even the lower bound exceeds | syndrome throughput below | or decoders (728 bits/us) below | or gates in flight below | or ancilla resets below |
  |---|---|---|---|---|
  | 1 day | 168.2 GB/s | 1,848 | 387,636 | 353,792 |
  | 1 week | 24.0 GB/s | 264 | 49,972 | 45,452 |
  | 1 month | 5.6 GB/s | 62 | 11,516 | 10,471 |

- Our program's static floor per sweep point (lower bound beside upper bound) is the `BOUNDS_TABLE` in report
  6.5: for example 101 d at 1 GB/s classical bandwidth, 45 d at 0.1% gates in flight. Its weakness: it has no
  critical-path term, so it ignores reaction time and gate times (3.86 h, bound by qubits, at most points).

## 3. Owner decisions in force (from this session; the session's memory files are local)

1. Every GE2021 result must pass the independent VM; compiler-checked figures are evidence, never "verified".
2. Machine specs are compiler *inputs* (`.machine` files); per-gadget specs are generated and human-readable
   (`<gadget>.spec.sysprog`); every output with fixed specs gets its own folder, and each sensitivity point gets
   its own folder (the OCaml tool `point_folder install` / `install-paper` / `verify`, `ftq_vm/ocaml/points`). Specs state their service
   window (`service_window: lo .. hi ns`).
3. Baseline machine = the resource figures behind the paper's title estimate (`paper_title.machine`); never describe
   it by a factory internal ("d1"). The factory is a system service (`request_magic` + resource contract);
   its internals and fault tolerance are out of scope; logical error *at the .qppm layer* (the L term) is in scope.
4. Report the shot gap (E10): the paper's success probability depends on its runtime through its own error law.
5. Route-coverage check: header word `routing all-gates | local-rounds` approved; data rounds in explicit or
   no-maintenance listings stay refused.
6. (2026-10-08) This session prototypes VM performance fixes; formalrv-70 gates and installs. Same for compiler
   speed: prototypes in scratch, byte-identical, independently reviewed, formalrv-89 installs.
7. (2026-10-08) Goals: study lower/upper bound sensitivity to machine specs (lower first); make one data point
   (compile + strict VM walk at one fixed machine) finish in about **5 minutes**.

## 4. Next steps, in order

1. **Baseline VM verdict.** Recompile the S-ACCX title-machine listing (54 min, 3.5 GB peak, md5 must be
   a65ecc9b): `Tools/gap_study/profiled_compile.py`. Then walk it strictly on the installed VM (e19f4c95 or
   later): `Tools/gap_study/strict_vm_walk.py` (default mode, `--require-specs --machine paper_title.machine`,
   no `--exact-footprints`). The last attempt was stopped by this consolidation at 125 CPU-min and 2.2 GB, without
   a verdict; before the speed-up a walk ran 16 h and 16 GB without one. Remaining risk: the IQFT, walked per
   rotation site, exceeded 4 GB in a stand-alone extract.
2. If admitted: `point_folder install-paper ...` (built by `dune build --root ftq_vm/ocaml ./points/point_folder.exe`; machine, `execution.inputs`, compile
   report, listing, VM verdict), release the owners.json claim, refill the report, commit.
3. Sweep VM verdicts (`Tools/gap_study/vm_sweep3.py`), one heavy run at a time, >= 9 GB free.
4. Lower bound: add a critical-path floor (the adders' 2,122 dependent decodes per lookup addition x 506,616
   additions x reaction time is about 3 h at 10 us) so the floor responds to reaction and gate times.
5. Compile speed (profile in `Reports/GapStudy_2026_10_08/profiles/compile_profile_8dc620b2.txt`, wall
   3,214 s): C1 contracts 2,349 s (of which C1 qubits 1,117 s) is 73%; P6 315 s; L2b 223 s; C5 97 s.
   C1 (`compiler/lib/qec_to_sys/sysc.ml` about 1430-1560 and `Sysc_qubits.qubits_contracts`) is assigned to
   this lane by formalrv-89; a prototype had just started when work stopped (nothing kept). First suspect:
   `gadget_values` re-folds every busy end per instance env. Then C5. P6, L2 demand, C4 syscalls and L2b
   powerProductRelease are formalrv-70's; L2b's `round_blocks` is shared, so tell formalrv-70 and formalrv-89
   before restructuring it.
6. VM speed: the IQFT is walked per rotation site (symbolic engine step L); a loop-compressed walk needs its
   own soundness argument. Reproducers: `Tools/gap_study/vm_reproducer_leaf.py`, `vm_reproducer_slices.py`
   (timings in `Reports/GapStudy_2026_10_08/profiles/`).

## 5. Open items owned by other sessions

- formalrv-89: the routing charge in pipelined loops sums trip peaks; the inner 27-step loop of `hadamards` is
  charged as if every route ran at once. Route latency 10 ns therefore compiles slower than 100 ns (report U12;
  `profiles/NOTE_route10_nonmonotone.md`). A design for a time-resolved charge goes to its owner's user first.
- formalrv-53: the verified pass chain does not yet support `when !m`, so `scripts/check_paper_generation.py`
  reports GE2021's verified-chain `.qec` as REFUSED. The owner chose to extend the chain; work in progress.
- formalrv-70: route-coverage check v3 (`--require-routes`) waits at its gate; then this lane applies the
  Python VM part and asks formalrv-89 to print `routing local-rounds`.
