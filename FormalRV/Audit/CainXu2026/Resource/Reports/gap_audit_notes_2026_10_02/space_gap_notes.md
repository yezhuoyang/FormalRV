# space_gap: space (atoms) and service demands, Cain-Xu 2026 vs the audited compile

Reader dimension `space_gap`. Read-only on the repo. Nothing was compiled or replayed; every repo-side
number is read from existing artifacts or derived by arithmetic from them
(`space_gap_check.py`, beside this file, reproduces every number below in under a second).

Paths are relative to `C:\Users\yezhu\Documents\FormalRV`. Paper = `Library/2603.28627/source/main.tex`.
`te/` = `compiler/_scratch/cainxu-sys-20260926/te/`.

Evidence levels: PAPER_TEXT, COMPILED (text of the R2 output), VM (count-only replay; capacities NOT
checked), MODEL (my arithmetic on those), UNCONFIRMED.

---

## 0. Headline

1. **The paper's space-efficient and balanced counts reproduce exactly** from its own code parameters
   (9,739 / 11,033 / 11,961 / 13,255). The time-efficient 102k reproduces only to +3.3 % (105,408), and its
   stated gamma range (98k / 102k / 130k) does not follow from the stated formula.
2. **Our 72,582,860 peak decomposes exactly** (to the qubit) as
   `23 x (5278 + 3822) + 1160 x 62,391`. It occurs in the adder's first Toffoli layer (`qclaInitG`), not in the
   lookup. 99.7 % of it is per-Toffoli overhead of our lowering of a parallel layer; the lookup phase (87 % of
   the runtime) needs about 0.24 M qubits.
3. **The 186.9 s schedule is admissible on no machine resembling the paper's.** The VM run is count-only.
   Even the idle data (121,394 atoms, data qubits only) exceeds 102k. The validating VM refuses the same
   parallel loops (`LOOP_BORROW_OVERLAP`). 1,160 concurrent trips each run their own syndrome round on the same
   13 data blocks, which is physically a double booking, not a space cost.
4. Two of the three "bandwidth excesses" in `vm.json` (classical 53.9x, ancilla 53.3x over the declared 1e6)
   are **per-request integer rounding**, not real rates. Only routing (1.44x) is a real excess of the declared
   machine, and that declared machine is a loose placeholder, not the paper's.
5. The paper budgets **no decoders, no classical memory, no reservoir atoms, no bridge ancillas and no
   factory surgery ancillas**; it says so for three of these.

---

## 1. The paper's atom counts, reproduced from its own inputs

### 1a. Footprint rule

- `main.tex:270`: "Size of a code indexed by i, including the data qubits and one basis (X or Z) of
  stabilizers, approximated by N_i ~ n_i + floor((n_i - k_i)/2)".
- `main.tex:213`: "We count the data qubits as well as one basis (X or Z) of ancilla qubits for measuring
  stabilizers by assuming that the X- and Z-stabilizers are measured sequentially."

### 1b. Space-efficient and balanced (table at `main.tex:602-622`)

| Zone | Formula | Value | Paper |
|---|---|---|---|
| Memory lp20 [[4350,1224]] | 4350 + 1563 | 5,913 | 5,913 |
| Memory lp24 [[5278,1480]] | 5278 + 1899 | 7,177 | 7,177 |
| Processor bb18 [[248,10]] | 248 + 119 | 367 | 367 |
| Processor lp(3,5) [[1122,148]] | 1122 + 487 | 1,609 | 1,609 |
| Resource | 5 x 367 + 10 x 73 (`main.tex:515` "5 N_f + k_f N_s") | 2,565 | 2,565 |
| Operation, SE, lp20 | (342+200) + (189+104) + (39+20), table `main.tex:462-483`, qubits + X checks | 894 | 894 |
| Operation, SE, lp24 | (364+208) + 293 + 59 | 924 | 924 |
| Operation, balanced, lp20 / lp24 | 542 + (813+460) + 59 / 572 + 1273 + 59 | 1,874 / 1,904 | 1,874 / 1,904 |
| **Totals** | | 9,739 / 11,033 / 11,961 / 13,255 | same |

All four totals reproduce exactly (MODEL from PAPER_TEXT).

Observations on what these totals contain:

- **RSA-2048 does not fit the 9,739 machine.** lp20 holds at most 1,224 logical qubits
  (`main.tex:224`: "can implement circuits with <=1224 and <=1480 logical qubits, respectively"). The RSA-2048
  circuit the paper uses needs 1,399 (`Library/2505.15917/source/assets/gen/logical-cost-table.tex:10`, last
  column). So RSA-2048 needs lp24: 11,033 (space-efficient) or 13,255 (balanced). The title's "as few as
  10,000" is the lp20 machine, which is the ECC-256 case. Not a compile gap; a reading caveat (AUTHOR,
  presentation).
- **One basis of check ancillas.** With both bases present the same four zones cost 12,505 / 14,149 / 17,010
  (SE lp20 / SE lp24 / balanced lp24): +28 %. The paper states the assumption; it does not state that the 1 ms
  cycle must then contain two sequential half-rounds.
- **Operation zone holds one ancilla configuration at a time.** `main.tex:448`: "it suffices to reserve an
  operation zone with enough qubits to accommodate the largest ancilla configuration ... (note that here we do
  not include ancilla qubits for the bridge systems, which are subleading in size)". Bridge qubits: omitted.
- **Factory surgery ancilla omitted.** `main.tex:515`: "the surgery ancilla is typically much smaller ... so we
  neglect it here and do not include it into the space cost of the operation zone." The paper's own scaling
  for it is O~(k_f d_s) (`main.tex:513`).
- **Reservoir not counted.** Fig. 1 shows "a zone for an atomic reservoir and reloading" (`main.tex:157, 171`),
  but `main.tex:626`: "The space cost can be computed by summing the number of physical qubits in each of the
  four zones." Atom-loss replenishment stock is zero in every total.
- **Cultivation retries inside the same footprint.** `main.tex:520`: "extra surface code blocks can be prepared
  in parallel ... without exceeding the maximum space cost after growth"; 1.25 expected attempts. No atoms
  budgeted for failed d=7 growth attempts.

### 1c. Time-efficient, P = 1,160 (`main.tex:774-780`)

Inputs: logical = GE2019 (3n + 0.002 n lg n = 6,189) + CLA ancilla "n - 2 log(n)" = 2,026 -> 8,215;
r = 30 %; five factory blocks of P logical; P/n_batch = 580 d=7 surface codes; operation zone gamma x 6P/r,
reduced by what the factory frees ("all of the surface code qubits and two factory blocks", `main.tex:778`).

| Term | Value |
|---|---|
| Processor: N(27,384, 8,215) | 36,968 |
| Factory: 5 x N(3,867, 1,160) | 26,100 |
| Cultivation: 580 x 73 | 42,340 |
| Freed after distillation | 52,780 |
| Operation zone gamma = 1 / 2 / 3 | 23,200 / 46,400 / 69,600 |
| **Total gamma = 1 / 2 / 3 (this reading)** | **105,408 / 105,408 / 122,228** |
| Paper (`main.tex:780`) | 98k / 102k / 130k ("102,000 +28,000 -4,000") |

- Agreement at gamma = 2 is +3.3 %. This matches `te/space_ledger.out`.
- The paper's range implies: base 98k, freed about 52k, operation zone about 28k per unit gamma. Freed 52k
  matches our 52,780. 28k per gamma is not 6P/r = 23,200 (it would be 6P/0.25 = 27,840, or something between
  the data count and the one-basis footprint 31,320). The base 98k is 7.4k below ours. I could not find the
  reading that gives all three numbers. UNCONFIRMED; the paper says "we do not specify the concrete block
  size" (`main.tex:774`) and "the operation zone size is an estimate" (`main.tex:778`).
- **In the paper's own model, at gamma <= 2 the operation zone costs zero atoms.** It is carved entirely from
  what the factory frees. Hence production and consumption can never overlap (non-pipelined factory), and the
  fix-up ancillas ("up to 3P ancilla logical qubits ... which could come from e.g. the factory codes that are
  freed", `main.tex:764`) compete for the same freed atoms as the surgery ancilla.

### 1d. What the time-efficient count leaves out

| Omission | Paper evidence | Size if charged | Owner |
|---|---|---|---|
| Second basis of check ancillas | `main.tex:213` (stated) | +16,349 (processor + factory; `te/space_ledger.out` H1) | AUTHOR (stated assumption, cost to cycle time unstated) |
| Operation zone while the factory runs (pipelining) | `main.tex:778` | +46,400 at gamma = 2 (`space_ledger.out` H2) | AUTHOR |
| The surgery gadget itself for ~1,160 parallel PPMs on a d~20-24 LP block | `main.tex:753`: demonstrated "on distance-~10 codes"; "Ongoing work further develops these constructions for LP codes" | gamma is a guess: "we consider gamma = 1-3" | AUTHOR (unconstructed) |
| The codes | `main.tex:758`: "Upcoming work finds codes ... >~600 logical qubits with 30% encoding rates" | cannot be checked | AUTHOR |
| CLA ancilla count | `main.tex:774` "n - 2 log(n)" = 2,026 | Draper in-place needs 2n - 2 - w(n-1) - floor(lg(n-1)) = 4,073: +2,047 logical = +9.2k atoms at r = 30 % (`space_ledger.out`) | AUTHOR (re-check against Draper's paper recommended; I took the ledger's formula, not re-derived) |
| T-injection surgery ancilla | `main.tex:778`: "We further assume that the ancilla cost for injecting T states during distillation does not exceed this bound." | unknown | AUTHOR (assumed) |
| Reservoir, bridge qubits, decoders, classical control | see 1b and section 5 | not budgeted | AUTHOR |

---

## 2. What makes our peak 72,582,860

### 2a. Where the peak is

Per-gadget service measurement of the same kernel without M3/M4
(`compiler/_scratch/pbc/vm/diag/measure19_pk19_m12.txt`, VM count-only):

| Gadget | qubits (above initial data) | factories | decoders |
|---|---|---|---|
| `unaryQROMSegCohTop` (the whole lookup, 162.6 s of 186.9 s) | 167,021 | 1 | 18 |
| `powerProduct` | 138,957 | 1 | 19 |
| `cxUnlookup` / `cxPhaseFixup` | 42,801,686 | 1 | 4,109 |
| `qclaInitP`, `qclaSumIn` | 43.3 M | 0 | 4,165 |
| `qclaPLevel`, `qclaGLevel`, `qclaCarry` ... | 64.7-64.8 M | 1,037-1,038 | 6,235-6,241 |
| **`qclaInitG`** (first Toffoli layer of the adder) | **72,423,246** | 1,160 | 6,973 |
| PROGRAM | 72,491,860 (= 72,423,246 + 68,614 initial) | 1,160 | 6,973 |

So the peak is one layer of 1,160 concurrent Toffolis in the carry-lookahead adder (10.64 s of the 186.9 s).
The lookup, 87 % of the time, peaks at 167,021 + 68,614 = 235,635 qubits in that kernel.

### 2b. Exact decomposition

From the text of `FormalRV/Audit/CainXu2026/CainXu2026Kernel.sysprog/qclaInitG.sysprog` (COMPILED):

- line 2: `for 0 <= k_pb < (n + 1159)/1160` (batches of 1,160; n = 2,077 gives two);
- line 3: `for 0 <= k__par < ... every 0 ns` (the trips of a batch are simultaneous);
- line 5: `@0 ns request_ancilla count=15834` (the CCZ state: three whole LP24 blocks);
- line 7: `release_ancilla count=257` after the 240 ms production wait (the factory workspace);
- three merges, each: `request_ancilla count=1`, `count=48`, and a 24-trip round loop
  `for 0 <= rv_s < 24 every 1090000 ns` holding `request_ancilla count=91`,
  `call surfaceRound(...)` (3,822 check ancillas of the data block, 1.01 ms) and
  `call surfaceRoundLogicalAncilla(...)` (3,822 check ancillas of the magic block), released at +1.652 ms.
  Round period 1.09 ms < 1.34 ms occupancy, so two consecutive rounds overlap;
- lines 5990-5993: the hoisted idle maintenance, one `surfaceRound` per data block
  (`rv_maint_patch < wExp + wMul + (ctrlWire + 1480)/1480` = 5 + 5 + 13 = 23 blocks).

Per trip: 15,834 + 3 x [2 x (3,822 + 3,822 + 91) + 1 + 48] = **62,391**.

| Contributor | Count | Share | Intrinsic to the paper's construction? | Owner |
|---|---|---|---|---|
| Data blocks, 23 x 5,278 | 121,394 | 0.17 % | Partly. 13 blocks hold 18,610 logical wires against the paper's 8,215 (5.6 blocks at k = 1,480); 10 blocks are the M3 patch register, one logical per block | OURS (layout 18,610 vs 8,215; M3 space-for-time) + AUTHOR (CLA ancilla undercount, ~2,047 logical) |
| Idle-block check ancillas, 23 x 3,822 | 87,906 | 0.12 % | Yes in kind; we keep both bases (3,822), the paper counts one (1,899) | AUTHOR (one-basis assumption) |
| CCZ outputs, 1,160 x 15,834 | 18,367,440 | 25.3 % | No. The paper hosts all P CCZ states in three factory blocks of P logical each: 3 x 5,220 = 15,660 atoms for all 1,160. We spend 15,834 per state (one logical per LP24 block) | OURS (factory output model; 1,173x the paper's) |
| Magic-block check ancillas, 1,160 x 3 x 2 x 3,822 | 26,601,120 | 36.6 % | No. Follows from one CCZ = three private LP24 blocks; the factor 2 is the overlap of pipelined rounds | OURS |
| Data-block check ancillas per trip, 1,160 x 3 x 2 x 3,822 | 26,601,120 | 36.6 % | No. 3,480 simultaneous merges each run a full syndrome round of "their" data block, but there are only 13 data blocks (49,686 check ancillas exist physically). This is the double booking the validating VM refuses | OURS as a count; the need behind it is AUTHOR (H4, the unconstructed parallel surgery) |
| Cat/helper qubits, 1,160 x 3 x 231 | 803,880 | 1.1 % | In kind yes (surgery ancilla); the paper's is gamma x 6P/r = 46,400 for the whole layer | OPEN (depends on the missing gadget) |
| **Total** | **72,582,860** | | equals `CainXu2026.vm.json` `peak_qubits_upper_bound` exactly | |

The same formula with 13 blocks gives 72,491,860, the `pk19_m12` figure, also exact. The service fields follow
the same pattern (all exact, MODEL on COMPILED/VM):

| vm.json field | Value | Identity |
|---|---|---|
| decoders | 6,983 | 1,160 x 6 + 23 |
| max_parallel_gates | 38,294,070 | 1,160 x (12 x 2,730 + 198) + 23 x 2,730 |
| classical_data_bandwidth | 53,937,426 | 1,160 x (12 x 3,822 + 558) + 23 x 3,822 |
| ancilla_bandwidth | 53,290,146 | 1,160 x 12 x 3,822 + 23 x 3,822 |
| qubit_routing_bandwidth | 1,437,240 | 1,160 x 1,239 |
| factories | 1,160 | the batch size |

### 2c. Verdict on the peak

- **The 72.6 M figure is not a resource estimate of the paper's construction. It is our envelope for granting
  H4** (many simultaneous PPMs in one block) by running 1,160 independent conventional surgeries at once.
  Attribution of the number: OURS (99.7 %).
- **The gap it stands for is the author's.** The paper's 46,400-atom operation zone presupposes a joint
  high-rate surgery gadget that measures ~1,160 logically disjoint PPMs per layer on distance-20+ LP codes,
  demonstrated only "on distance-~10 codes" (`main.tex:753`). Without it, `te/GAP_LEDGER.md` section 5 measures
  6,792 s per lookup-addition (x14.7) with the trips serialised (`sw/g35_bser`). No VM JSON exists for that
  serial run, so its peak is UNCONFIRMED; by the lookup figures it should be a few 10^5 qubits.
- **A lower bound on our side that does not depend on H4:** the lookup phase needs about 235,635 qubits
  (kernel without M3/M4), i.e. 2.3x the paper's 102k, before any parallel layer. Its parts: 13 blocks with both
  bases (118,300), one CCZ in three LP24 blocks with their rounds, and the merge ancillas.
- Removing only the pipelined-round overlap gives 39,186 per trip and a 45.7 M peak (MODEL).

---

## 3. Count-only mode: demand against capacity

`CainXu2026.vm.json`: `"status":"LOCATION_COUNT_ONLY"`, `"full_resource_validation":false`,
`"allocation_lifetimes":"not_validated_structured"`, `"mode":"count_only: capacity and budget checks skipped"`.
`Resource/System/README.md`: "it does not check them against the machine's capacities."
`CainXu2026.sysspec` first line: "Loose admission ceilings (not claims)".

| Demand (VM, count-only) | Value | Declared `CainXu2026.machine` | Ratio | Paper-like machine (~102k atoms) | Ratio |
|---|---|---|---|---|---|
| peak qubits | 72,582,860 | 1e12 | fits | 102,000 | **712x** |
| initial data alone | 121,394 | 1e12 | fits | 102,000 | **1.19x** (the idle program does not fit) |
| max parallel gates | 38,294,070 | 1e12 | fits | <= 51,000 disjoint pairs | **751x** |
| decoders | 6,983 | 1e12 | fits | none budgeted | n/a |
| factories | 1,160 | 1,160 | equal | P = 1,160 | equal |
| classical bandwidth | 53,937,426 bits/us | 1e6 | **53.9x (as reported)** | not stated | n/a |
| ancilla bandwidth | 53,290,146 qubits/us | 1e6 | **53.3x (as reported)** | not stated | n/a |
| routing bandwidth | 1,437,240 qubits/us | 1e6 | **1.44x** | not stated | n/a |
| classical memory | 9.88e9 bits | no capacity field | n/a | none budgeted | n/a |

Reading the two 53x figures correctly (MODEL; the VM was not rerun):

- The reservation rule is `ceil(1000*N/D)` per request with "Integer upward rounding"
  (`MachineSpectable.md:142-152`).
- `surfaceRound` requests its 3,822 ancillas one at a time (`request_ancilla count=1`, COMPILED), and the diag
  file gives `surfaceRound qubits=3822 ... classical_data_bandwidth=3822 ... ancilla_bandwidth=3822`. So every
  single-qubit request is charged 1 qubit/us (true rate 0.01 at reset 100 us) and every measured bit 1 bit/us
  (true rate 0.0025 at measure 400 us).
- De-rounded: ancilla preparation about 533,000 qubits/us and syndrome readout about 135,000 bits/us. Both are
  below the declared 1e6. **The reported 53x excesses are a unit artifact of per-qubit requests (OURS, R2
  emission + VM rounding), not real overloads.** A strict replay would nevertheless refuse them as printed.
- Routing has no such rounding (route latency 1,000 ns): 1.44x over the declared machine is real under that
  machine. The 1 us route latency is itself a placeholder; atom transport is not microsecond-scale.

Admissibility conclusion:

1. Declared machine, strict mode: not admitted (three bandwidth axes as printed; and the validating VM stops
   earlier at `LOOP_BORROW_OVERLAP`, `te/VM_STATUS.md` section 2).
2. Any machine near 102k atoms: not admitted. The data blocks alone are 121,394 atoms, 209,300 with their
   check ancillas.
3. Therefore **186.9 s is a compiler clock under H4 with unbounded space, not a runtime on the paper's
   machine.** The time gap (11.2x) and the space gap (712x) are not simultaneously attained by any machine:
   quoting 11.2x as "the gap" understates it, quoting 712x overstates it.

### 3a. Sensitivity of space to the machine (MODEL, exact at P = 1,160)

peak(P) = 23 x 9,100 + P x 62,391, where P is `factories` (the compiler batches parallel layers by it):

| factories P | peak qubits | x 102k | paper's time claim at that P |
|---|---|---|---|
| 1 | 271,691 | 2.7 | (serial; not the time-efficient architecture) |
| 10 | 833,210 | 8.2 | |
| 100 | 6,448,400 | 63 | paper: 67k atoms at P = 100 (`main.tex:780`) -> 96x |
| 580 | 36,396,080 | 357 | |
| 1,160 | 72,582,860 | 712 | 102k |

- The space gap is linear in P and vanishes only as P -> 1, where the time gap grows instead
  (`te/sensitivity_model.out`: P = 100 gives 5.9x in the W2 model). There is no machine setting where both
  gaps are small.
- Round timing: the factor 2 on check ancillas exists because the round period (1.09 ms) is shorter than a
  round's ancilla occupancy (1.34 ms). Any setting that removes the overlap (longer period, shorter
  measure/reset) drops the peak to 45.7 M and changes time.
- A qubit cap Q admits at most (Q - 209,300)/62,391 concurrent Toffolis: zero for Q < 271,691.
- Time-side capacity thresholds already measured in the W2 model (`te/sensitivity_model.out`): concurrent
  two-qubit gates below 39k, syndrome readout below 77 bits/us, transport above 5.8 us per layer, decoder
  reaction above 3.3 ms each grow the gap by 10 %. The paper states none of these.

---

## 4. Logical qubits and the factory model

### 4a. Logical qubits

| | Logical qubits | Source |
|---|---|---|
| Paper, time-efficient RSA-2048 | 8,215 (6,189 + 2,026) | `main.tex:774`; `te/space_ledger.out` |
| Audited `.prog` layout | 57,625 | `space_ledger.out` |
| Kernel as compiled (after `fold` + `relayout`) | 18,610 (`ctrlWire = 18609` in `CainXu2026.inputs`) -> 13 LP24 blocks | `Resource/System/CainXu2026.inputs` |
| + M3 patch register | +10 blocks, one logical each | `qclaInitG.sysprog:5990`; `initial_data_qubits` 121,394 = 23 x 5,278 |
| After two unbuilt `.prog` restructurings | 10,477 | `space_ledger.out` |
| Residual vs paper | +2,262, of which +2,047 CLA ancillas | `space_ledger.out` |

- 18,610 vs 8,215 is OURS (address zones, coset scratch, full exponent register and its record copy; the
  semiclassical QFT and shared lookup output are not built).
- The residual +2,047 is AUTHOR per the ledger (out-of-place vs in-place CLA ancilla count).
- In atoms at the paper's footprint: 13 blocks = 93,301; 23 blocks = 165,071; the paper's processor = 36,968.

### 4b. The `.machine` factory specs

```
spec factory:     output_qubits: 5278,  workspace_qubits: 257, latency: 1000 ns
spec factory_ccz: output_qubits: 15834, workspace_qubits: 257, latency: 1000 ns
machine: factories: 1160, magic_state_latency_ns: 1000
```

| Aspect | Paper | Our spec | Faithful? |
|---|---|---|---|
| Production time | 8 x 15 x n_batch = 240 cycles = 240 ms per batch of P (`main.tex:762`) | latency 1,000 ns ("buffered"); the 240 ms is charged by the compiler as a wait inside the schedule: `@240000000*(...)/1160 + 100000 ns` in `qclaInitG.sysprog` | Time: yes in the compiler clock (full batch 240 ms, partial batch pro rata, consistent with "As soon as the produced CCZ states are fully consumed, another batch is produced", `main.tex:770`). Not VM-checked: `te/VM_STATUS.md` "The VM has no stock model, so this throughput is not VM-checked". OURS |
| Workspace per CCZ | time-efficient: (26,100 + 42,340)/1,160 = 59 atoms; balanced: 2,565/10 = 256.5 | 257 | It is the bb18 factory of the 10k/balanced architectures, 4.3x the time-efficient figure. Immaterial: 0.3 M total, released before the peak |
| Number of factories | one factory of five blocks producing P states | 1,160 independent single-state factories | Count used as the parallelism P only |
| Output | P CCZ states spread over three factory blocks of P logical each (`main.tex:505`, "CCZ^{(x)k_f}"): 15,660 atoms for all 1,160 | three whole LP24 blocks per CCZ state: 15,834 atoms each, 18.37 M in a layer | **No. 1,173x.** OURS. It also forces 6 private syndrome rounds per Toffoli (26.6 M ancillas) |
| Factory surgery ancilla, T-injection | neglected / assumed within gamma (`main.tex:515, 778`) | none | Both omit |
| Cultivation retries, heralded failure of a batch | "very close to 1" (`main.tex:513`), 1.25 attempts | none | Both omit |
| Space sharing with the operation zone | operation zone carved from freed factory atoms | independent | Ours is the more generous to parallelism and the less generous in space |

So the factory **time** model is paper-faithful at the compiler level; the factory **space** model is not, and
it is one third to two thirds of our peak (CCZ outputs 25 %, their rounds 37 %).

---

## 5. Classical side

Paper:

- No decoder count, decoder latency, classical memory or control budget appears anywhere. The only
  "Decoding" paragraph (`main.tex:546-551`) describes the offline simulation decoder: "an ensemble of belief
  propagation with localized statistics decoders (BP-LSD)", "100 iterations", "an ensemble of five decoder
  instances per syndrome". No real-time claim.
- It acknowledges an unbudgeted classical cost: `main.tex:448` "this space saving comes at the cost of
  increased overhead in classical processing and control, as one must construct the distinct surgery gadgets in
  real-time and adaptively program the corresponding ancilla configurations."
- 1 ms cycle is assumed (`main.tex:177`: "Here we assume a 1 ms stabilizer measurement cycle"), with no
  reaction time.

Ours (VM count-only, H4 granted):

| | Value | Note |
|---|---|---|
| decoders | 6,983 = 6 per concurrent Toffoli + 1 per data block | each a decode of up to 24 rounds x 7,644 syndrome bits (`decode_syndrome rounds=24`, band width 183,456) |
| decoder latency | 1 ms flat (`decoder_latency_ns: 1000000`) | a uniform reaction time; an assumption of ours, not derived from decoder count or bandwidth |
| classical memory peak | 9.88e9 bits (records 9.878e9, Pauli frame 1.45e8, Clifford frames 440) | README flags it "under investigation": M3/M4 raise it 12x over `pk19_m12` (0.80e9); VM artifact or real, not established. OPEN |
| `records_read_unwritten` | 5.3e12 | reported, not charged |
| lookup phase alone | 18 decoders | `measure19_pk19_m12.txt` |

Attribution: the absence of any classical budget is AUTHOR. The size of our classical figures is tied to the
same parallel-layer lowering as the peak (6,960 of 6,983 decoders are the 1,160 x 6), so the number is OURS
and the 9.88e9 is OPEN.

---

## 6. Things I could not confirm

- The reading that yields the paper's 98k / 102k / 130k exactly.
- The peak of the H4-withheld schedule (`sw/g35_bser` has no VM JSON).
- The de-rounded bandwidth figures: derived from the documented rule and the per-gadget diag, not from a VM
  run with batched requests.
- Draper's in-place ancilla count 4,073: taken from `te/space_ledger.py`, not re-derived from
  `Library/quant-ph.0406142`.
- The per-gadget table is from `pk19_m12` (no M3/M4). For `pk20_m1234` only the program-level JSON exists; the
  identity 72,582,860 = 23 x 9,100 + 1,160 x 62,391 shows the peak is the same adder layer, but the lookup
  phase footprint with the 10 patch blocks is not separately measured.
- Whether a strict (capacity-checking) replay of this kernel has ever been attempted on the declared machine.
