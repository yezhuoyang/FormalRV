# sens_compiled: existing COMPILED machine-spec sensitivity evidence, Cain-Xu 2026 audit

Scope: read-only collection, 2026-10-02. Nothing was compiled or replayed for this note. All paths are under
`C:\Users\yezhu\Documents\FormalRV` unless absolute. `te/` = `compiler/_scratch/cainxu-sys-20260926/te/`.
Helper scripts (mine, scratchpad): `sens_compiled_collect.py`, `sens_compiled_table.py` (generated section 7).

Evidence levels: COMPILED = number printed from an OCaml R2 `.sysprog` clock (`breakdown.py` spans in `end.txt`,
4 significant digits); VM = VM report (mode stated); MODEL = closed-form estimate; PAPER_TEXT = paper quote.

## 0. Bottom line

1. Of the 85 run directories in `te/sw/`, 59 produced a `.sysprog`. **Only two are machine-spec variations**:
   `dec10ms` (decoder_latency_ns 1 ms -> 10 ms) and `route100us` (route_latency_ns 1 us -> 100 us), both against
   `base`, all three on the OLD 1338 s kernel (tb5 generation: `k0/cx.qec`, `qecsys_cx14.exe`, `sweep.sh` flags).
   Every other run varies the compiler binary, the flag set or the `.qec` program at a fixed machine.
   The `tq*` runs are not timing variants: they are failed full-program compiles (`tqb/cx.qec`), no `.sysprog`.
2. Ten runs (pk17..pk20) differ from `cx_buffered.machine` by one added field, `frame_update_ns: 1000 ns`.
   It is required by the M4 frame-register lowering, not a sensitivity point (no pair differs in it alone
   with the same binary).
3. **No compiled sensitivity point exists on the current 186.9 s kernel (pk20_m1234)** for any machine field.
4. No compiled point exists, on any kernel, for: gate1q_ns, gate2q_ns, measure_ns, reset_ns,
   magic_state_latency_ns / factory latency, pauli_frame_update_ns, frame_update_ns, factories (P),
   qubits, max_parallel_gates, decoders, the three bandwidths, or factory contract fields. For the capacity
   fields no compiled point CAN exist with the present tools: R2 takes them as given ceilings (1e12 / 1e6)
   and the only VM replay of the kernel is count-only ("capacity and budget checks skipped").
5. The existing sensitivity table in `GAP_LEDGER.md` section 5 is MODEL-level (`te/sensitivity_model.py`, on the
   idealised "W2" 47.4 s kernel), not compiled. Its baseline round (0.92 ms, 20 gate layers) differs from
   the compiled round (1.01 ms, 25 CNOT layers; section 4).

## 1. Compiled pure machine-spec points (same binary, flags, .qec; machine differs)

Common setup, from `te/sweep.sh` defaults and `sw/<run>/stdout.log` ("Compiled k0/cx.qec -> ..."):
`qecsys_cx14.exe k0/cx.qec --machine sw/<run>/cx.machine --system-spec k0.sysspec --resource-audit
--compact-expressions`, flags = sweep.sh list (TIGHT_DIVISION, LOCAL_CHECKS, CONCURRENT_EXTRACT,
COLLECT_SUMMARY, CONSERVATIVE_IDLE_CLOCK, PARALLEL_IDLE, TRANSVERSAL_READ, LOCAL_ENCODER, EXCLUSIVE_BRANCHES,
PEEL_LAST, COLORED_ROUNDS, CAT_CHECK, REPRESENTATIVE_LOGICAL, SHARED_ENCODER, MERGED_ROUND, MERGE_IDLE,
MERGE_DECODE, COMBINE_SITES, PORT_READ_ANY_K, MAGIC_BATCH=1160, MAGIC_BATCH_NS=240000000, PIPELINE_CAT),
witness `rsa2048_zr.inputs`. The binary is not logged; `qecsys_cx14.exe` is the sweep.sh default and its
mtime (09-27 05:19) precedes the runs (08:02-08:11). The machine block in each `.sysprog` header equals the
run's `cx.machine` (checked by `sens_compiled_table.py`).
Caveat: this kernel generation uses `PIPELINE_CAT` under `MERGE_IDLE`, which `GAP_LEDGER.md:7-10,49` records
as NOT admitted by VM v42. So these points are COMPILED but belong to a schedule later declared invalid.

| run | machine change | kernel s | lookup s | unlookup s | adder s | modexp days (x504,192) |
|---|---|---|---|---|---|---|
| `sw/base` | none (= `cx_buffered.machine`) | 1338 | 1270 | 53.71 | 14.39 | 7,808 |
| `sw/dec10ms` | decoder_latency_ns 1,000,000 -> 10,000,000 | 1735 | 1638 | 76.84 | 19.17 | 10,125 |
| `sw/route100us` | route_latency_ns 1,000 -> 100,000 | 1348 | 1279 | 53.85 | 14.41 | 7,866 |

`surfaceRound` / `surfaceRoundLogicalAncilla` spans are 0.00101 s in all three: neither field enters the
memory round.

### 1a. Decoder latency (reaction per feed-forward step)

The clock is affine in the latency (R2 adds `Lit decoder_latency_ns` per decode job on the path,
`compiler/_scratch/pbc/tree/lib/rules2.ml:1181-1187,1306`), so the slope is a count of serial decode waits.

| part | T(1 ms) | T(10 ms) | delta s | serial decode waits = delta / 9 ms | arc elasticity ln(T2/T1)/ln 10 | point elasticity at 1 ms | at 10 ms |
|---|---|---|---|---|---|---|---|
| kernel | 1338 | 1735 | 397 | 44,100 | 0.113 | 0.033 | 0.254 |
| lookup | 1270 | 1638 | 368 | 40,900 | 0.111 | 0.032 | 0.250 |
| unlookup | 53.71 | 76.84 | 23.13 | 2,570 | 0.156 | 0.048 | 0.334 |
| adder | 14.39 | 19.17 | 4.78 | 531 | 0.125 | 0.037 | 0.277 |

(4-digit spans: totals carry +-1 s, i.e. +-110 waits on the kernel row.) Sub-gadgets: powerProductRelease
16.7 -> 23.49 s, cxPhaseFixup 20.3 -> 29.86 s, powerProduct 8.757 -> 12.93 s.
Consistency check: 40,900 waits / 2,047 lookup tree vertices = 20.0 per vertex, the "lookup node cycles 20"
of `te/tb5_waterfall.txt`; 44,100 x (24 x 1.09 ms + 1 ms) = 1,198 s = 90% of the kernel. So in this kernel
there is one decode wait per surgery cycle and the kernel is a chain of surgery cycles.
Linear law (COMPILED slope, linear by construction): T_kernel(L) = 1294 s + 44,100 x L.

### 1b. Route latency

| part | T(1 us) | T(100 us) | delta s | serial routes = delta / 99 us | arc elasticity ln(T2/T1)/ln 100 | point at 1 us | at 100 us |
|---|---|---|---|---|---|---|---|
| kernel | 1338 | 1348 | 10 (+-1) | ~101,000 | 0.0016 | 0.00008 | 0.0075 |
| lookup | 1270 | 1279 | 9 (+-1) | ~91,000 | 0.0015 | 0.00007 | 0.0071 |
| unlookup | 53.71 | 53.85 | 0.14 | ~1,410 | 0.0006 | 0.00003 | 0.0026 |
| adder | 14.39 | 14.41 | 0.02 (+-0.01) | ~200 | 0.0003 | 0.00001 | 0.0014 |

Reading: `route_latency_ns` is NOT the atom-transport time per gate layer. With `FORMALRV_LOCAL_CHECKS` the
extraction round contains no `route` op at all (section 4), so a 100x slower route changes the kernel by 0.75%.
In this machine atom transport is implicitly inside `gate2q_ns` = 20 us. The compiled route point therefore
says nothing about the paper's dominant hardware time scale ("readout and motion, which can be 100\,$\mu$s to
several ms", `Library/2603.28627/source/main.tex:177`).

### 1c. Near-points that are NOT pure

- H4 (parallel PPMs in one block): `sw/g33_b` (462.3 s) vs `sw/g35_bser` (6,792 s; adder 12.52 -> 5,994 s),
  same `kb/cx.qec`, same machine, but binary cx33 vs cx35 and flag `FORMALRV_PAR_SERIAL_SHARED=1`
  (`GAP_LEDGER.md:152-162`). It is a compiled sensitivity to a machine *capability* (high-rate parallel
  surgery, `main.tex:766`), expressed as a compiler flag, on the 462.3 s generation. Not re-measured on pk20.
- Factory latency 240 ms in the machine file vs "buffered": `te/ta2`, `te/tb1` were compiled with
  `magic_state_latency_ns: 240000000` (sysprog headers), `te/tb2..tb5`, `tz1` with 1000 ns. tb1 (03:29) and
  tb2 (03:53) would be the closest pair, but their `.qec` differ (prep logs: CZ 2 vs CZ 3) and no spans were
  ever extracted for ta2/tb1..tb4 (no end.txt). I did not run `breakdown.py` on their ~100 MB listings.
  So there is NO usable compiled point for factory latency.
- `pk16_m124` (pbc14, no `frame_update_ns`) vs `pk17_m124` (pbc17, field present), same `km124b/cx.qec`:
  both 234.3 s. Binary differs; weak evidence only that the field's presence does not move the clock.
- `MAGIC_P` / `MAGIC_NS` overrides exist in sweep.sh/sweep2.sh but no script in `te/` sets them; every run
  is at 1160 / 240 ms as far as the scripts show (per-run environment is not logged).

## 2. Transfer of the two points to the 186.9 s kernel (pk20_m1234) - MODEL, not measured

pk20 differs in program (.qppm after PBC M1-M4), R1 flags, R2 binary (`qecsys_pbc20`), flags (sweep2.sh +
15 more, `FormalRV/Audit/CainXu2026/Resource/System/README.md`), and scheduling (no pipelining under
MERGE_IDLE, round 1.32-1.5 ms).

- Decoder latency. Structure argument: one decode job per 24-round window survives in pk20
  (`CainXu2026.vm.json`: decode_syndrome 366,828, decoded rounds 8,823,786, ratio 24.05). If the critical
  path is still a chain of surgery windows each followed by one decode wait, the number of serial waits is
  between 186.9 s x 0.033 = ~6,200 (tb5 share) and 186.9 s / (24 x 1.01 ms + 1 ms) = ~7,400 (a pure chain of
  unmerged windows). Expected: T(10 ms) = 186.9 + 9 ms x (6.2k..7.4k) = 243..254 s
  (1.30..1.36x; 1,417..1,480 d); point elasticity at 1 ms 0.033..0.040; absolute slope 6-7x smaller than
  tb5's 44,100. Risk: M3/M4 replaced record-conditioned fix-ups by classical frames and M3 added transversal
  readouts, so waits per window may have changed either way. UNCONFIRMED until one pk20 compile with
  `decoder_latency_ns=10000000` is run (about 85 min of compile, by `te/sw_pk20_m1234.out`: 5,099 s).
  Note: 6.2k..7.4k waits x 1 ms = 6-7 s per lookup-addition, i.e. 37-45% of the paper's whole 16.62 s budget
  would be reaction time alone at a 1 ms reaction; the paper models none.
- Route latency. tb5 had ~2.3 serial routes per surgery cycle. pk20 uses `FORMALRV_MERGE_ROUTE_ONCE`
  (sweep2.sh), one route per merge. Total dynamic routes in pk20 are 50.8 M (vm.json) but they are parallel.
  Expected serial routes ~1e4, so route 100 us adds ~1 s (0.5%). Elasticity stays < 0.01.
- Neither transfer tells us anything about gate2q/measure/reset or capacities.

## 3. Baseline `FormalRV/Audit/CainXu2026/Resource/System/CainXu2026.machine`, field by field

It is byte-identical to `te/sw/pk20_m1234/cx.machine` = `te/cx_buffered_frame.machine` =
`te/cx_buffered.machine` + `frame_update_ns`. "VM demand" = `CainXu2026.vm.json` `service_reservations` /
`peak_qubits_upper_bound` (count-only mode, all-taken upper bounds, one lookup-addition).

| field | value | origin | paper evidence | binding? (VM demand, count-only) |
|---|---|---|---|---|
| qubits | 1e12 | ours, "unlimited" | paper claims ~102,000 atoms (`main.tex:230` "102,000 qubits are required for \rsa\ (\mbox{$P=1{,}160$})") | never binding; demand 72,582,860 (712x the paper's count; envelope) |
| factories | 1160 | paper P | `main.tex:228` "\trsatime\ for \rsa\ ($P=1{,}160$)"; `:780` | demand = 1160 = capacity. Semantics differ: paper has "five factory blocks each encoding $P$ logical qubits" (`:776`); ours is 1160 service slots |
| max_parallel_gates | 1e12 | ours, "unlimited" | none | never binding; demand 38,294,070 |
| decoders | 1e12 | ours, "unlimited" | none (offline BP-LSD, 100 iterations, `:547`) | never binding; demand 6,983 concurrent jobs |
| classical_data_bandwidth | 1e6 bits/us | ours | none | demand 53,937,426 > 1e6 as reported (see note) |
| qubit_routing_bandwidth | 1e6 qubits/us | ours | none (motion only qualitatively, `:177`, `:240`) | demand 1,437,240 > 1e6 as reported |
| ancilla_bandwidth | 1e6 qubits/us | ours | none | demand 53,290,146 > 1e6 as reported |
| gate1q_ns | 10,000 | ours | only the total: `:177` "Here we assume a 1\,ms stabilizer measurement cycle" | time field |
| gate2q_ns | 20,000 | ours (must absorb atom transport per layer) | same | time field, 49.5% of the round |
| measure_ns | 400,000 | ours | same; `:240` "measurement times from $\sim$1\,ms to $\sim$1\,$\mu$s" as future | time field, 39.6% of the round |
| reset_ns | 100,000 | ours | same | time field, 9.9% of the round |
| route_latency_ns | 1,000 | ours, effectively free | none | compiled elasticity 0.0016 (old kernel) |
| decoder_latency_ns | 1,000,000 | ours (one cycle; a guess) | paper states no reaction time / decoder latency | compiled elasticity 0.033 at 1 ms (old kernel) |
| magic_state_latency_ns | 1,000 | ours: "buffered" handoff | production time is `:763` "$8\times15n_\text{batch}$", n_batch = 2 (`:780`) = 240 cycles | not the production rate; see below |
| pauli_frame_update_ns | 1,000 | ours | none | classical; no point |
| frame_update_ns | 1,000 | ours, authored for M4 frame register (`docs/design/CLIFFORD_FRAME_PBC.md:899`) | none | classical; no point |
| factory.output_qubits | 5,278 | ours: one LP24 block (n = 5278, `PaperInputs/components/CainXu2026Codes/LP24/AUDIT.json` code [5278,1480,24]) | - | space only |
| factory_ccz.output_qubits | 15,834 | ours: 3 x 5278 | - | space only |
| factory*.workspace_qubits | 257 | provenance not found in repo docs; my guess: ceil(2565/10), from `:520` "using $2{,}565$ total qubits" for k_f = 10 CCZ. UNCONFIRMED | - | space only |
| factory*.latency | 1,000 | ours ("buffered") | - | - |
| factory*.gates/decoders/bandwidths | 1 | placeholders | - | - |

Notes.
- Factory production (240 ms per batch of 1160) is NOT a machine field. R2 charges it through environment
  flags `FORMALRV_MAGIC_BATCH=1160`, `FORMALRV_MAGIC_BATCH_NS=240000000` as an amortised wait
  `240e6 * k / 1160` ns before each request (`compiler/_scratch/pbc/tree/lib/rules2.ml:1864, 4493-4496`;
  the literal `240000000*(1160 - ...` appears 14,705 times in `CainXu2026Kernel.sysprog/qclaGLevel.sysprog`).
  `te/VM_STATUS.md:72-74`: "The VM has no stock model, so this throughput is not VM-checked." So P and the
  factory period cannot be varied through the machine file, and the audited `.machine` under-describes the
  machine that the clock actually assumes.
- Bandwidth demand note. The three bandwidth "demands" exceed the declared 1e6. The VM uses a conservative
  integral-rate reservation (per `FormalRV/Examples/GadgetServices/MACHINE_VARIANTS.md`: "ceil(1000/resetNs)
  qubits/us"), so 53.3 M ancilla and 53.9 M classical are probably one unit per concurrent 100 us / 400 us
  operation (true rates ~0.53 M qubits/us and ~0.13 M bits/us, below 1e6), while routing (1 us latency) would
  be a true 1.44 M qubits/us. I did not trace the VM source to confirm units: UNCONFIRMED. What is certain:
  the replay is `LOCATION_COUNT_ONLY`, "capacity and budget checks skipped", so the kernel has never been
  admitted against its own declared machine, and "1e6 is effectively unlimited" is not established.

## 4. What the compiled round is made of (COMPILED structure -> exact round partials)

`CainXu2026Kernel.sysprog/surfaceRound.sysprog` (the LP24 memory round, "spans 1010000 ns"), op times:
request_ancilla x3822 at 0; H x1911 at 100 us; 25 CNOT layers at 110, 130, ..., 590 us (38,220 CNOTs = 3822
checks x weight 10; widest layer 2,730); measures from 310 us to 610 us (+400 us); releases to 1,010 us.
No `route`, no `decode_syndrome` inside the round.

  R = reset_ns + gate1q_ns + 25 x gate2q_ns + measure_ns = 100 + 10 + 500 + 400 = 1,010 us.

| field | share of R = elasticity of the plain round |
|---|---|
| gate2q_ns | 0.495 |
| measure_ns | 0.396 |
| reset_ns | 0.099 |
| gate1q_ns | 0.010 |
| route / decoder / frame latencies | 0 |

Consequences (MODEL, derived from the compiled gadget; merged/bridged rounds are 1.09-1.5 ms and add
joint-check layers of the same primitives, so kernel elasticities should be close to these shares times
(1 - decode share - factory-wait share), i.e. gate2q ~0.45-0.5, measure ~0.35-0.4, reset ~0.1):
- The paper's 1 ms cycle on LP24 with our 25-layer colouring requires <= ~20 us per CNOT layer INCLUDING
  atom transport, at 400 us readout + 100 us reset. The paper gives no layer count and no gate/motion time.
- With the repo's other Cain-Xu component machine (`PaperInputs/components/CainXu2026Codes/LP24/input.machine`:
  25/50/550/250 us, sized as 4x50+550+250 = 1 ms for a weight-4 surface round, `MachineSpectable.md:843`),
  the same schedule gives R = 250 + 25 + 1250 + 550 = 2,075 us (2.05x). Not compiled on the kernel.
- All 3,822 ancillas are live at once (both check bases in one round). The paper's space model counts "one
  basis ($X$ or $Z$) of ancilla qubits for measuring stabilizers by assuming that the $X$- and
  $Z$-stabilizers are measured sequentially" (`main.tex:213`). A sequential-basis round would have two
  reset+measure phases per cycle (~1.4 ms at our values with 10 layers per basis). Our round is therefore
  time-favourable and space-unfavourable relative to the paper's own space model; `measure_ns`/`reset_ns`
  sensitivity would roughly double under the paper's model. MODEL only.
- `sensitivity_model.py` uses 20 layers x 21 us + 500 us = 0.92 ms; the compiled round is 25 x 20 us + 510 us
  = 1.01 ms. The model's thresholds (transport > 5.8 us, < 39k concurrent gates, reaction > 3.3 ms) are for
  the idealised W2 kernel and should not be quoted as compiled.

## 5. Other compiled machine-related evidence for Cain-Xu components

- `PaperInputs/components/CainXu2026Surface7/{input,one,two}.machine` are byte-identical (11,033 qubits, 16
  gate slots, 4 decoders, 1 bit/us, 1 qubit/us, 25/50/550/250 us, route 1 ms, decode 1 ms, magic 120 ms).
  "one" vs "two" differ in the program (one vs two calls: sysspec runtime 96.4 ms vs 191.8 ms), not in the
  machine. No machine sensitivity there.
- `PaperInputs/components/CainXu2026Codes/LP24` (same tight machine, different compiler = resource-review
  build, VM status RESOURCE_VALIDATED with full_resource_validation true, `AUDIT.json`): one LP24 round has
  reservation horizon 3,828,147,000 ns and 24 rounds 91,852,528,000 ns (`CainXu2026Codes/README.md` table),
  i.e. 3.827 s per round against 1.01 ms on the kernel machine: x3,790 for the same code when capacities
  (16 gate slots, 1 qubit/us routing with 1 ms route) bind. This is the only capacity-CHECKED compiled
  number for an LP24 round; it is a different compiler/schedule, so it is a contrast, not an elasticity.
  3.827 s ~ 3,822 checks x 1 ms route: my reading is that routing serialises it (MODEL inference).
  BB18: 250.4 ms per round (248 checks).
- Negative controls (`CainXu2026Codes/README.md:66-70`): seven altered machines per code (fewer qubits, no
  decoder, zero classical/routing/preparation bandwidth, longer gate, omitted release) must be refused; all
  14 are. They show the VM checks each field on these components; they give no elasticity.
- `FormalRV/Examples/GadgetServices/MACHINE_VARIANTS.md`: synthetic machines, explicitly "not inferred
  hardware claims about the three papers". Not Cain-Xu evidence.

## 6. Fields with NO compiled sensitivity point

| field | any compiled point? | best available | suggested point (pk20 flags, one compile each ~85 min; one at a time) |
|---|---|---|---|
| decoder_latency_ns | yes, old 1338 s kernel only | section 1a | pk20 at 10 ms (and 100 us) |
| route_latency_ns | yes, old kernel only | section 1b | low priority |
| gate2q_ns | none | round formula (section 4); model table | pk20 at 50 us and 100 us (atom transport per layer) |
| measure_ns | none | round formula; model | pk20 at 1 ms and 100 us |
| reset_ns | none | round formula | pk20 at 250 us |
| gate1q_ns | none | round formula (1%) | low priority |
| magic_state_latency_ns / factory latency / P | none (flag-driven; ta2/tb1 unevaluated, impure) | model: P = 100 -> 5.9x on W2 kernel | MAGIC_P=100 / MAGIC_NS variants on pk20 |
| pauli_frame_update_ns, frame_update_ns | none | 9.9 M frame updates total (vm.json), serial count unknown | pk20 at 1 ms (classical feed-forward as slow as a decode) |
| qubits, max_parallel_gates, decoders | none; cannot bind in count-only mode | VM demand 72.6 M / 38.3 M / 6,983 | needs capacity-checking VM replay or a capacity-aware R2 |
| classical/routing/ancilla bandwidth | none | VM demand (units unconfirmed) | same |
| parallel surgery capability (H4) | flag pair on 462.3 s kernel (x14.7) | section 1c | PAR_SERIAL_SHARED on pk20 |

## 7. All 85 run directories in te/sw (generated by sens_compiled_table.py)

Baseline for the diff: `te/cx_buffered.machine`. "inferred" binaries = newest `qecsys_*.exe` whose mtime
precedes the run's cx.machine; flags per run are not logged (base set = sweep.sh / sweep2.sh; extra flags only
where a doc names them). Spans in seconds unless marked d (days; cp* runs are the coset preparation, not the
kernel; pk14/pk15 are defective compiles). Kernel generations: `base`, `dec10ms`, `route100us`, `pl_base` =
cx14 with k0 or kpl (1338 s, 942 s); `all_*`, `g_*`, `g28`-`g30` = v3 (905.5 -> 415.4 s; the 415.4, 444.4
and 545.5 s listings were later declared invalid); `g31`-`g35` = v4 (656.9 / 537.3 / 462.3 s); `pbc*`, `pk*`
= PBC fork (462.3 -> 186.9 s); `cp*` = coset preparation; `tq*`, `g36`/`g37` = failed or timed-out compiles.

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
