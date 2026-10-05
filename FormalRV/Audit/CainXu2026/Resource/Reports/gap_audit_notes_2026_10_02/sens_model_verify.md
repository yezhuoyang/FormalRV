# sens_model_verify: adversarial check of the "sens_model" findings

Nothing was compiled, built or replayed. I re-read the paper lines, the machine file, the VM report, the VM
source, the compiled listing members and the scratch sweep runs, and re-ran the reader's script.

Files of mine (scratchpad):
- `sens_model_verify_calc.py` — the arithmetic below (imports the reader's `sens_model.py`);
- `sens_model_verify_scan.py` — lists every `te/sw/*/cx.machine` that differs from the pk20 machine;
- `sens_model_verify_rerun.out` — re-run of `sens_model.py`; byte-identical to the reader's `sens_model.out`.

## Verdicts

| ID | Verdict | One line |
|---|---|---|
| SM-1 | CONFIRMED | Round formula and numbers reproduce; the "paper elasticities" are our round's composition, not the paper's. |
| SM-2 | CORRECTED | Numbers reproduce (model). Attribution is mixed, not AUTHOR alone; decode share at baseline is 4.9 %, not 6 %. |
| SM-3 | CONFIRMED | Two routes per fan round is in the listing. Everything off-baseline is model. |
| SM-4 | CONFIRMED | The serial loop of `pauli_frame_update` is in the listing at the cited lines. |
| SM-5 | CORRECTED | Numbers right. The doc cited (§16b F1) calls the ceiling a deliberate conservative charge, not a defect. |
| SM-6 | CORRECTED | Two of the three "exceeded" factors (x53.9, x53.3) are per-instruction rounding in the VM, not physical rates. |
| SM-7 | CORRECTED | Bandwidth rows and scenario (a2) rest on mixed units. Qubit/gate/decoder peaks are confirmed as adder peaks. |
| SM-8 | CORRECTED | The paper does state P = 100: 8.7x10^2 days (fig. 3b). The reader's rule gives 302 d. |
| SM-9 | CORRECTED | True for machine fields. A compiled assumption point exists (`g35_bser`). The +/-10 % is unsupported. |
| SM-10 | CONFIRMED | `FORMALRV_MAGIC_BATCH_NS=240000000` in `te/sweep2.sh`; `240000000*k/1160` in the listing. |

## Primary-source checks that passed

- **Paper quotes.** main.tex:177, :226, :240, :763, :766, :770, :780 all read as quoted, in context.
  The paper has no reaction, decoding-time, transport or bandwidth parameter (grep over main.tex). It does
  say at :448 that dynamic surgery "comes at the cost of increased overhead in classical processing and
  control", without a number.
- **Machine.** `Resource/System/CainXu2026.machine` matches the reader's baseline exactly.
- **VM report.** `CainXu2026.vm.json`: status `LOCATION_COUNT_ONLY`, `location.mode` "count_only: capacity
  and budget checks skipped", runtime 186,888,087,444 ns, peak qubits 72,582,860, gates 38,294,070,
  decoders 6,983, classical 53,937,426, routing 1,437,240, ancilla 53,290,146. All as quoted.
- **Compiled clock.** `te/sw/pk20_m1234/end.txt`: 186.9 s (lookup 162.6, unlookup 13.38, adder 10.64).
  97 d x 86,400 / 504,192 = 16.622 s; 186.888 x 504,192 / 86,400 = 1,090.6 d.
- **Memory round.** `surfaceRound.sysprog` spans 1,010,000 ns: requests at 0, H at 100 us, 25 CNOT layers at
  110 to 590 us, last measure at 610 us, last release at 1,010 us. No `route` in it.
- **Fan round (SM-3).** `unaryQROMSegCoh.sysprog` line 126, `every 1202000 ns`: H, route (1 us), request
  (100 us), 33 two-qubit layers, H, route (1 us), CNOT, measure. So 2 routes and 34 two-qubit layers per round.
  Lines 3016 (1,162,000) and 4862 (1,202,000) have the same shape.
- **Leaf frame loop (SM-4).** Lines 5804-5807: `for 0 <= j < W every 2000 ns:` over a guard on the table
  bit, holding two `pauli_frame_update X data[...181]` at +0 and +1,000 ns. The reader's quote is a paraphrase
  of the syntax. The period is charged for every j, whether or not the table bit is set.
- **Idle maintenance (SM-5).** Line 113 holds `1010000*((max + 1009999)/1010000 - 24) + 1000000*(...) +
  25240000` with max = max(fan span, 28,021,000). The fan span tops out at 31,460,193 ns, giving 32 rounds
  and 33,320,000 ns.
- **Sweep runs (SM-9).** Only `sw/dec10ms` (decoder 10 ms, 1,735 s) and `sw/route100us` (route 100 us,
  1,348 s) have a machine that differs from baseline; `sw/base` is 1,338 s. Every `sw/tq*` has a baseline
  machine and a Python traceback in `end.txt`.
- **Script.** Re-run output identical. Scenario arithmetic checked by hand for (b) (round 4.010 ms, paper
  385 d) and (c) (round 0.146 ms, paper 14 d).

## Corrections

### SM-6 and SM-7: the bandwidth "exceedances" are a rounding rule

`compiler/_scratch/vm_bigint/v45mem/resource_vm.ml`:
- line 63: `rate line count duration = ceil (1000*count / duration)`;
- line 3170-3174: classical demand = rate(record bits, duration); ancilla demand = rate(qubits, duration);
  routing demand = rate(qubits, duration);
- line 3429: `budget_check ... "CAPACITY_NOT_ADMITTED" service_names.(i) n (machine ...)`, skipped only when
  `FORMALRV_VM_LOC_COUNT_ONLY=1` (line 1961).

The listing requests and measures ancillas one at a time (`request_ancilla count=1`, 3,822 per round;
`measure ... -> syndrome[...]`, one bit each). So each request counts ceil(1000/100000) = 1 qubit/us (true
0.01) and each measure counts ceil(1000/400000) = 1 bit/us (true 0.0025). The reported "rate" is the number of
instructions in flight.

The peaks decompose exactly into 23 blocks plus 1,160 adder trips (`sens_model_verify_calc.py`):

| Peak | Value | = 23-block base | + 1,160 x per trip |
|---|---|---|---|
| qubits | 72,582,860 | 23 x (5,278 + 3,822) = 209,300 | 62,391 |
| parallel gates | 38,294,070 | 23 x 2,730 = 62,790 | 32,958 |
| decoders | 6,983 | 23 | 6 |
| ancilla "qubits/us" | 53,290,146 | 23 x 3,822 = 87,906 | 45,864 = 12 x 3,822 |
| classical "bits/us" | 53,937,426 | 87,906 | 46,422 = 12 x 3,822 + 558 |
| routing qubits/us | 1,437,240 | 0 | 1,239 |

Consequences:
- **Physical rates.** Ancilla: 53,290,146 single-qubit requests over 100 us = 532,901 qubits/us, below the
  declared 10^6. Classical: about 134,844 bits/us if all are single-bit 400 us measures (the 558 per trip
  were not identified), below 10^6. Only routing (x1.44) is a real rate, because a route lasts 1 us.
- **VM rule.** By line 3429 a checked replay would refuse this listing on its own machine, because it compares
  the same inflated numbers. The reader called this "unconfirmed"; the source settles it (I did not run it).
  `te/VM_STATUS.md` adds that a full replay already refuses parallel trips with `LOOP_BORROW_OVERLAP`.
- **The 10^6 values are not claims.** `CainXu2026.sysspec` line 1: "Loose admission ceilings (not claims): the
  measuring VM reports actual demand." The paper states no bandwidth.
- **Scenario (a2), 15.0x, is an artifact.** The reader's per-trip demand uses VM instruction counts (46.5k,
  45.9k) while the lookup demand uses true rates (98 bits/us, 1,152 qubits/us), a factor 400 and 100 apart.
  With true per-trip rates (116 bits/us, 459 qubits/us) only routing binds: 807 trips, 187.6 s, 11.28x.
- **Bandwidth rows of the capacity table** (thresholds 3.0 M, 372k, 2.99 M, 368k) are in the same mixed
  units and should be dropped.
- **Confirmed by the decomposition:** the reader's unverified assumption that the VM peak belongs to the
  adder's 1,160-wide layers. Per trip: 62,391 qubits, 32,958 gates, 6 decoders.
- **"No schedule at 102k atoms"** is trivially true: `initial_data_qubits` = 121,394 = 23 x 5,278 already
  exceeds 102,000. The "18,610 logical wires against 8,215" figure I could not confirm.
- **Lookup steady demand** (250k qubits, 75k gates, 36 decoders) is the reader's estimate; UNVERIFIABLE.

### SM-8: the paper gives a P = 100 runtime

Figure 3b (`figure_3.pdf`, bar annotations): P = 100, "8.7x10^2 days", "~68,000 qubits"; P = 1,160,
"9.7x10^1 days". main.tex:780 has n_batch = 2 for both.

| | P = 1,160 | P = 100 | ratio |
|---|---|---|---|
| paper (figure) | 97 d | 870 d | 8.97 |
| reader's "paper rule" | 97 d | 302 d | 3.12 |
| ours (reader's model) | 1,091 d | 1,439 d | 1.32 |

So the right comparison at P = 100 is 1,439 d (MODEL) against 870 d (paper claim): **1.65x**, not 14.8x
(wrong comparator) and not 4.76x (reader's rule, which misses the paper by a factor 2.9). The qualitative
statement holds and is stronger: the paper is far steeper in P than our compile. Our P = 100 number is
not compiled.

### SM-2: attribution and share

- The omission of any reaction time is the paper's (it needs feed-forward for CZ fix-ups, main.tex:764-766).
- The number of decodes that block the schedule (7 per node and so on) is our compile's choice. Whether
  each must block was not examined. So the slope of the gap in decoder latency is partly OURS.
- The model's derivative at baseline is 9,203 decodes on the critical path = 9.2 s = 4.9 %. The quoted
  elasticity 0.062 is a +/-25 % finite difference that crosses a ceiling step.

### SM-5: not listed as a defect

`docs/design/CLIFFORD_FRAME_PBC.md` §16b defines F1 as maintenance running *after* the group. The ceiling
came with the fix: "It also charges ceil(group span / round span) rounds ... That is more rounds than
before, not fewer", and §16g calls it sound. Whole rounds are physical; only the trailing decode (1 ms of
the 1.86 ms) is arguable. OURS as a conservative charge, about 1 % of the kernel.

### SM-9: validation and the +/-10 %

- The "validation" divides the old 1,338 s by the *current* kernel's 28.021 ms merge to get 47,750 surgeries,
  then applies 1 decode and 2 routes each. `GAP_LEDGER_v2.md:40-41` says "surgeries route once per merge" and
  "about 44,000 decodes". The rule is fitted after the fact and is not the rule the model uses for pk20.
- `te/sweep.sh` (used for base, dec10ms, route100us) sets `FORMALRV_PIPELINE_CAT=1` without
  `FORMALRV_MERGE_ROUTE_ONCE`; `te/VM_STATUS.md` says that combination is not VM-valid. The two compiled
  points are on a kernel that was later withdrawn.
- So no evidence bounds the model's off-baseline error. +/-10 % is the reader's guess.
- A compiled *assumption* point exists and was not used: `te/sw/g35_bser/end.txt`, 6,792 s per
  lookup-addition (adder 5,994 s) with parallel trips serialised, against 462.3 s (`g33_b`), on the older
  A + B kernel (`GAP_LEDGER.md` §5). The reader's capacity model has one adder trip at 66 ms, so 20,668
  serial trips are about 1,370 s before stretching; the compiled serial adder is 4.4 times that.

## Missed in this dimension

1. **Rounds per surgery.** The kernel runs 24 rounds per surgery (LP24, d = 24); the paper charges 2d/3 = 13.3
   cycles at d = 20 (main.tex:489, :766). The model hard-codes 24. `GAP_LEDGER.md` §5 lists this as a
   sensitivity row (13.3 / 20 / 24). It is a factor 1.8 on every surgery and belongs in a spec sweep.
2. **Parallel surgery (H4) is the dominant sensitivity** and has a compiled point (above): x14.7 on the old
   kernel. It is a yes/no assumption of the paper (main.tex:766), not a machine field.
3. **The VM's rate rule** (per-instruction ceiling) makes every bandwidth figure in `vm.json` an instruction
   count. Any report quoting "54 M bits/us" inherits this.
4. **Per-trip space.** Each adder trip holds 62,391 qubits: 15,834 for one CCZ state (three whole LP24 blocks
   per state, `spec factory_ccz`) and 12 blocks' worth of check ancillas. That is where 72.6 M comes from.
5. **The paper's own statement on classical overhead** (main.tex:448) and on hardware speed-ups
   (main.tex:240, "runtimes on the scale of hours or even minutes") bracket scenarios (b) and (c).
6. **Route latency is not in the memory round.** `surfaceRound` has no route; transport there is folded into
   `gate2q_ns`. So `route_latency_ns` only prices surgery routing, and the "1 us is not physical" remark
   applies to fan and merge rounds only.
