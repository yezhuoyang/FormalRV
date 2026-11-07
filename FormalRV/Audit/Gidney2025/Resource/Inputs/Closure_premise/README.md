# Machine with the paper's premises declared (draft, gap attribution phase 1)

[Strict point](../Strict_q1054k_shares/README.md) · [Gap attribution method](../../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md) · [Premise layer](../../../../../../docs/design/PREMISE_LAYER.md) · [Faithfulness ledger](../../Reports/FAITHFULNESS_LEDGER.md) · [Gap attribution, 2026-10-09](../../Reports/GAP_ATTRIBUTION.md)

This is the strict point's machine ([`../Strict_q1054k_shares/local_q1054k.machine`](../Strict_q1054k_shares/README.md)) with three premises declared: `spec premise.bridged_measure` (item 4), `spec premise.addition` and `spec premise.lookup` (items 9 and 10, through the `call` kind). A figure compiled with `qec_sys_staged --opt premise=…` is conditional on each premise it uses. The audited figure is the one without it.

This is a draft for figure A of the owner's gap attribution (3 November 2026). Nothing on this machine has been run at the paper point.

Line numbers are those of the paper's source, `Library/2505.15917/src/main.tex` (1,719 lines), checked on 3 November 2026.

## Inventory: what the paper relies on without demonstrating, for runtime or qubits

Classes:
- (a) already a value of the stored machine;
- (b) an existing premise kind;
- (c) a new premise kind is needed;
- (d) the paper states no cost, so it cannot be priced.

| # | The paper's claim | Line | Stated cost | Class | Where it stands |
|---|---|---|---|---|---|
| 1 | Six magic state factories, each 3 × 4 hot patches | l.1170–1171 | 6 factories of 16,224 qubits | (a) | `factories: 6`; `factory_ccz` workspace 12,168, with its three output blocks requested by the listing |
| 2 | A CCZ state takes 114.7 rounds, rounded up to 150 | l.1186–1189 | 150 µs | (a) | `factory_ccz` and `factory_autoccz` `latency: 150000 ns` |
| 3 | The factories run continuously, one state every 25 µs, so a pipelined adder never waits | l.1192 | a 25 µs supply period | (a), with the supply rule | F27: on [`../Closure_supply/`](../Closure_supply/README.md) the compile gives 6.978 d, and the VM refuses at 1,153,445 qubits against 1,054,000. It is the supply rule's claim, not a premise's |
| 4 | One lattice-surgery step at d = 25 is 25 µs: the merged patch's seam checks are measured in its own d rounds of the 1 µs cycle | l.1192, l.1223 | 25 µs a surgery step | **(b)** `bridged_measure`, latency 25 µs | F22, below. Ours: a merge is d rounds of a 1,325 ns round with its cat contacts (1,175 ns without), plus its extraction, decode and split |
| 5 | The 1 µs code cycle; d = 25 hot patches of 2(d + 1)² qubits | l.1161–1162, l.1223 | 1 µs | (a) | 4 × 50 + 550 + 250 ns; `Surface [[625,1,25]]` |
| 6 | A control system reaction time of 10 µs | l.91, l.1223 | 10 µs | (a) | `decoder_latency_ns: 10000`; our syndrome transfer and the queueing for a decoder come on top (F31) |
| 7 | A cultivated T state costs 30,000 qubit-rounds at 10⁻⁷ | l.1185–1186 | 30,000 qubit-rounds | (a) | `spec factory`, 23,000 ns on 1,352 qubits (ours, from the claim) |
| 8 | Phase-gradient T states at 10⁻⁷/4, with four neighbour patches | l.1650–1651, l.1663 | none apart | (a) | served as item 7, so understated ([`../Paper/README.md`](../Paper/README.md)) |
| 9 | The largest additions, f = 33 into loop 4's output register, take at most 2 ms: 32 CCZ states at 25 µs (800 µs), doubled for the uncompute (1,600 µs), rounded up | l.1195–1201 | 2 ms | **(c)** an operation premise | ours 67.7 ms at the point of 2026-10-09 (GAP_ATTRIBUTION §2.5) |
| 10 | The largest lookups, w₁ = 6 address bits in loop 1, take at most 2 ms: 63 surgery layers of 25 µs (1,575 µs), rounded up | l.1203–1207 | 2 ms | **(c)** | ours 160.3 ms |
| 11 | The largest phaseups, 6 address bits, take at most 1 ms (8 CCZ states, less than half a lookup's surgery) | l.1209–1212 | 1 ms | **(c)** | ours 30.1 ms on average |
| 12 | The adder cell (one AND, three CNOTs) fits one 25 µs period. Its Clifford gates fold into the AND's measured Pauli products (the adder identity's three Z-parity products) | l.1192, l.1329–1338, l.1346–1348, l.1516 | 25 µs a cell | the folding is specified, so it is ours; the period is items 4 and 9 | `carry-fold` builds the folding; at the paper point C4 refuses it with `frame-order` (lane mac round 7) |
| 13 | Clifford corrections teleported into Pauli products and applied after the operation, "rather than in a reaction limited fashion" | l.1413 (the quotation), l.1346–1348, l.1509–1519, l.1558–1559 | none on the path | specified, so ours | built: `\|AutoCCZ>` fix-ups as readout bases chosen after the decode (S-ACCX), `software-frames`. The rest is ours: a guard priced as taken (F32, a VM design limit) |
| 14 | Delayed-choice routing qubits for those corrections, not tallied as a factory | l.1349–1350 | no qubits | (d) | ours: `factory_autoccz`'s six routing tiles |
| 15 | Streaming the exponent from cold to hot storage during loop 1 | l.1176–1180 | none ("future work") | (d) | G-stream. Ours, 10.377 s a prime (9.1%) at the point of 2026-10-09 |
| 16 | Yoked-surface cold storage, 430 qubits a logical including workspace (arXiv 2312.04522) | l.1163, l.1168 | qubits a logical | (a) | the `YokedSurface2D_d11_w16_ws` code and its maintenance (`spec inputs.maintenance@…`, outer period 94.77 ms). Our outer checks are under-counted (GAP_ATTRIBUTION §3.3) |
| 17 | The board: 897,864 qubits, reported as under one million | l.1168–1176 (897,864 at l.1174, the million at l.1176) | 897,864 | (a) | `PaperMachine_q1M` (1,000,000); the strict point needs 1,054,000 (attributed by region, GAP_ATTRIBUTION §3) |
| 18 | At most 1,409 active logical qubits, registers reused between loops | l.1157, l.1167, l.1173 | 1,409 | (d) for the premise layer | a count without its layout; no premise kind can lower qubits. `compact-layout` (F29) is ours |
| 19 | Routing between patches | not stated | none | (d) | ours: 100 ns a route, 121,680 qubits/µs |
| 20 | Decoders: the paper states a reaction time, not a count | l.1223 | none | (d) | ours: 1,550 decoders |
| 21 | n − 1 Toffolis for an n-bit addition, while its F08 reads a carry-out this count leaves out | l.993 (the count; ledger G25 F09) | n − 1 | (d) | authors' gap: an inconsistent count, not a construction |
| 22 | The last carry CNOT absorbed at fixed weight | ledger G25 F15 (no line of the source states it; the adder's mock-up is l.1326–1352) | none | (d) | authors' gap: no construction does it |
| 23 | Assumption 2; 9.2 shots for 9 samples; the linear count 1 − S − ε/S | l.785–792 (Assumption 2 at l.789–791), l.1216 (9.2 shots) | 9.2 shots | expected time only, not a System premise | granted as hypotheses in the success hierarchy (`PaperPointMultiRun`); F35's step does not follow (`linear_count_not_implied_at_point`) |
| 24 | 10⁻¹⁵ logical error per logical-qubit round at d = 25 | l.1157–1161 | the rate | (a) for the hierarchy | expected time only: the hierarchy's rates |

So figure A has one existing premise (item 4) and one new kind (items 9–11). The class-(d) items (14, 15, 18–22) stay authors' gaps with no number. Item 15 is the largest: a tenth of a prime at the point of 2026-10-09.

## The premise declared here (class b)

| Premise | Paper's claim | Declared | Source of each value |
|---|---|---|---|
| `bridged_measure` | one lattice-surgery step at d = 25 is 25 µs (l.1192): a measurement of a Pauli product across two or more hot patches, extraction, decode and split included | latency 25,000 ns | d = 25 rounds of the 1 µs cycle (l.1192, l.1223) |

It declares no workspace and no services: **ours**, as in [Pinnacle's premise machine](../../../../Pinnacle/Resource/Inputs/Assumed/Closure_premise/README.md). The paper prices no surgery's physical gates or decoding separately; a declared service would only contend more. The blocks it measures stay held for its 25 µs.

**The restriction to hot patches is built** (shared batch r10, `premise=bridged_measure@Surface`). The plain `premise=bridged_measure` replaces every merge on two or more blocks, including the merges with the yoked cold blocks (loop 1's stream-in and stream-out, the lookups' cold reads). Their cost is item 15, which the paper does not state, so pricing them at item 4's claim would be a stand-in. Phase 2 therefore grants the premise with `@Surface` only: a merge on any block of another code stays ours.

## The kind items 9–11 need (class c): `call`, built in the shared batch r10

`--opt premise=NAME:GADGET` turns each call of GADGET, or of a copy of it (a unit named GADGET or GADGET__…), in the units the run reaches into one `premise name=NAME`:
- **What it holds and writes.** It holds every data qubit the callee's body touches, its callees' included, as a hull over the callee's loops. It writes every c-register band the callee writes, at its end.
- **What it replaces.** The callee's ancillas, factory states, syndrome and decodes; its workspace is the declared one.
- **Refusals.** A call whose addresses have no literal hull at the call is refused, naming the address. A generic gadget called with symbolic widths is such a case.
- The design is in `docs/design/PREMISE_LAYER.md`.

**The gadget mapping** (settled against `tbl:subroutine-tallies`, l.1046–1075, and the operations' definitions, l.985–997, where subtractions and comparisons count as additions):

| Paper's operation | Claim | Our gadgets, each call (and each copy's) one premise | Not covered |
|---|---|---|---|
| addition, at most 2 ms (`addition`) | l.1195–1201 | `gidneyAddNoCarry` (loop 1's addition, called directly); `addConstNoCarry`, `conditionalAddPNC` (loops 2, unloop 2, the modular back-additions of loop 3), `gidneyModAddSub` (loops 3 and 4, unloop 3), `gidneyCompare` (the comparisons of loop 4 and unloop 3) | none. Each wrapper calls one `gidneyAddNoCarry`; a wrapper that is itself a premise is not lowered inside, so its generic body, called at symbolic widths, needs no copies named |
| lookup, at most 2 ms (`lookup`) | l.1203–1207 | `lookupPP` (loop 3's startup, two in each step of loop 4 and of unloop 3) | loops 1 and 3 run their lookups inline: the power product, the writes and `powerProductRelease` in the step's own body, with no call to grant. They stay ours. Loop 1's is the paper's largest lookup (w₁ = 6) |
| phaseup, at most 1 ms | l.1209–1212 | none | every phaseup (loop 4, unloop 3's body and cleanup) is inline: two `powerProduct` calls, a record-parity grid and two `powerProductRelease` calls in the step's body. It stays ours unless the program factors it into a gadget, which is a change of the program, not a premise |

- **Each claim bounds the largest instance of its operation**: the f = 33 addition, the w₁ = 6 lookup, the 6-address phaseup. So granting it to every call of that operation, smaller ones included, is the paper's own claim (l.1214–1215 multiplies every operation by these durations).
- **Our steps call more additions than the tallies count.** Loop 4's step calls `gidneyModAddSub`, `conditionalAddPNC` and `gidneyCompare`, three additions against the tallies' 1.5 (l.1061); unloop 3's step likewise calls three against 2.5 (l.1063). With the premise each costs 2 ms, so this excess stays in A − P as ours.
- **The declared values.**
  - Latency: the paper's claim (2 ms each).
  - Workspace: the paper's compute region, 7 × 18 hot patches (170,352 qubits, l.1170–1171). The operations run in it: the six factories and three columns of workspace. The paper gives no operation's space apart from it, and the premise replaces the operation's factory requests as well.
  - Services: 0, as for item 4.
  - The paper-point machine declares `addition` and `lookup` with these values.

## Small point (3 November 2026, `gOnePrime(0)`)

The small point is one prime at P = 1, m = 4, D = 5, f = 4, d = 25. It uses the cold `.qec` of lane mac's F29 run without `compact-layout` and the round-7 small-point recipe with `factory-supply`. The machine is that point's supply machine with the three declarations above appended (`addition` and `lookup` at 2 ms on the compute region's 170,352 qubits).

- Compiler: `closure/missing-features` 048b629fa with the shared fixes r11 (below). VM `070b95d3`, `--require-specs`.
- Memory: under 3 GB throughout.
- The `call` options: `premise=addition:gidneyAddNoCarry`, `…:addConstNoCarry`, `…:conditionalAddPNC`, `…:gidneyModAddSub`, `…:gidneyCompare` and `premise=lookup:lookupPP`.

| Figure | Premises | Runtime | Peak qubits | Executions |
|---|---|---:|---:|---:|
| audited (the premise machines without the option) | none | 37,196,427 ns | 369,032 | |
| `--opt premise=bridged_measure` (143 constructions) | `bridged_measure` | 27,878,254 ns | 388,226 | 721 |
| `--opt premise=bridged_measure@Surface` | the same; the small point has only the `Surface` code | 27,878,254 ns | 388,226 | 721 |
| the `call` options | `addition`, `lookup` | 43,845,043 ns | 514,152 | 12, 5 |
| `bridged_measure@Surface` and the `call` options | all three | 40,535,864 ns | 506,456 | 184, 12, 5 |

- **#35 is fixed** (shared batch r10). The compiler under-counted a presence loop of an enclosing loop's index (`p/2^k%2` over the five targets of a fan-out merge in `prepMaskedP__s5`). The VM's compressed walk charges that loop at every index; the compiler, walking each trip at its own index, charged it only where the bit was 1. The merge the premise removed had hidden it.
- **The VM refused the call premises until the compiler matched the VM's charge for them.** The compiler now charges each premise's workspace and latency (r10) and the classical traffic of the records it writes (r11).
- **The `call` kind now covers a presence loop on a caller's value** (`1 - (1 - trunc%32)` in `prepMaskedP__s5`) at its shape's bound (r11).
- **The call premises are slower here than ours.** The paper's 2 ms is for an f = 33 addition and a 6-address lookup, while this point's are 4 and 5 bits wide; the compute-region workspace also raises the peak. At the paper point the same claim is far below ours (GAP_ATTRIBUTION §2.5: 67.7 and 160.3 ms).

## Phase 2: the paper point (3 November 2026)

Figure C is the closure recipe of round 7: the stored strict recipe plus QEC `clone-fan-widths`, `defer-frames`, `toggle-fold`, `parallel-copies` and System `merge-prep`. Its cold `.qec` is in lane mac's scratch. Figure A is C with every stated premise:
- `premise=bridged_measure@Surface`;
- the `call` premises `addition` on `gidneyAddNoCarry`, `addConstNoCarry`, `conditionalAddPNC`, `gidneyModAddSub`, `gidneyCompare`, and `lookup` on `lookupPP`;
- this machine.

The compiler is `closure/missing-features` 47e6eb929 with the shared fixes r12; the VM is `070b95d3`, `--require-specs`.

| Figure | Compile | VM (strict) |
|---|---|---|
| C, the round-7 listing (md5 `25c4c94a`; this compiler regenerates it byte for byte) | 510,299,656,074,194 ns | `RESOURCE_VALIDATED`, 510,299,656,074,194 ns = **5.906 d**, 1,053,667 qubits (2,076 CPU-s, 5.4 GB) |
| A, all premises | refused at C6: `ancilla_bandwidth` 167,116 at t = 250 ns against 166,776, twice after admission control | |
| A, with `ancilla-headroom=4000` (listing md5 `f8702db3`) | 248,101,241,863,988 ns (2.871 d, contract) | **refused**: `CAPACITY_NOT_ADMITTED`, 1,184,698 qubits against 1,054,000 |
| `bridged_measure@Surface` alone, with the headroom (127 merges lowered) | 398,572,131,950,776 ns (4.613 d, contract) | **refused**: `CAPACITY_NOT_ADMITTED`, 1,054,177 against 1,054,000 |
| the `call` premises alone, with the headroom (54 additions, 5 lookups lowered) | 290,455,665,067,842 ns (3.362 d, contract) | **refused**: `CAPACITY_NOT_ADMITTED`, 1,184,698 against 1,054,000 |

**Where A exceeds the machine: the addition premise's workspace beside our own live qubits.**
- The calls-only figure is refused at the same peak as A, so the 130,698 qubits over the machine come from the `call` premises, not the surgery premise.
- The VM's footprints locate the peak in `gLoop1`: 522,010 qubits against C's 398,782. The same holds through `tailAfterPrimes` and `gPrimes` (681,688 against 547,532).
- `gQftMeasure`, where the readout's additions are premises too, gives 440,166 against 316,938.
- The rise in `gLoop1` and `gQftMeasure` is 123,228 (in `gPrimes`, 134,156): the paper's 170,352-qubit compute region declared as one addition's workspace, less the adder's own ancillas it replaces.
- In loop 1 the addition follows the lookup, which stays ours (inline). Our machine also counts the factories apart from the compute region, while the paper's region holds them.
- So the paper's region does not fit beside the rest of our live qubits on the 1,054,000-qubit machine. As instructed, the workspace is not shrunk (it is the paper's region), and A is recorded as refused. The attribution (`premise_attribution`) needs a validated A, so it is not computed.

**The surgery premise alone is 177 qubits over.** Its compressed schedule overlaps more blocks than the compiler's admission control allowed for. The compiler admitted the program; the VM's peak is 1,054,177.

**Two compiler fixes the runs needed (shared r12).**
- The `call` kind's data ranges for one call are joined when their starts differ by a number. Before the fix the VM refused A with `DUPLICATE_OPERAND`: `addition`'s ranges `625*(rv_database - 1279) + …` and `625*(rv_database - 1280) + …` overlapped.
- Its hulls read listing tables (`rvCatLayers`), take spans through multi-family addresses, and accept a gadget known only by its copies (`conditionalAddPNC__W_v…`, `lookupPP__W_v…`).

**Not affected by issue #36.** This recipe has no `patch-loads`. The figures predate lane big's fix for it, which can only raise printed contracts.

## Phase 3: a like-for-like pair on a raised machine (3 November 2026)

**Why A does not fit the stored machine: loop 1's lookup is inline in the source.** The source program writes it into `gLoop1`'s own body (`Gidney2025.prog`, `gadget gLoop1`): the power product, the table's CX fan-out, then `gidneyAddNoCarry`, then the measured uncomputation (`mxDescending`, the Z fix-ups, `powerProductRelease`).
- No pass inlines it, and no recipe makes it a call. Its uncomputation follows the addition, so one `lookupPP` call cannot hold it.
- Making it a call would change the program: a compute gadget and an uncompute gadget around the addition. That is not a premise.
- So the `lookup` premise cannot reach the paper's largest lookup, and the addition premise's 170,352-qubit region sits beside the inline lookup's live qubits.

**The raised machine (ours): [`local_q1200k_d1800_premise.machine`](local_q1200k_d1800_premise.machine).** It is this folder's premise machine with two fields raised, and nothing else changed:
- **`qubits: 1200000`.** A's peak is 1,184,698 qubits, so 1.2 M is the smallest round figure that admits it.
- **`decoders: 1800`.** On 1.2 M qubits with 1,550 decoders, the strict VM refuses A on decoders: a reservation of 1,738 against 1,550.
  - The compiler's root check prints the same 1,738 (`C1 root … decoders 1738/1550 ABOVE`): 880 for the program at its callees' printed peaks and 858 for the background maintenance. The bound is not exact, so the compiler does not refuse on it, and the VM decides. The compiler and the VM agree.
  - The paper states no decoder count (item 20), so 1,800 is ours, the smallest round figure that admits A.

The reason for both raises is the uncovered inline lookup and its consequence. They are our assumptions, not the paper's.

**Figures on the raised machine.** Compiler `closure/missing-features` 47e6eb929 + r12; VM `070b95d3`, `--require-specs`. All four, and C on the stored premise machine below, were rerun on the VM of record `3e1d8ee4` on 6–7 November 2026 with the same status, runtime and peak ([lane mac](../../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md#vm-of-record-3e1d8ee4-6-november-2026)). C and A share the C recipe, `ancilla-headroom=4000` and the machine:

| Figure | Premises | Runtime | Peak qubits | Executions | Share of the gap C − P closed |
|---|---|---:|---:|---:|---:|
| C | none | 487,662,731,234,294 ns = **5.644 d** | 1,100,791 | | |
| the surgery premise alone | `bridged_measure@Surface` | 370,473,302,060,422 ns = 4.288 d | 1,124,353 | 8,397,478,196 | 26.4% |
| the call premises alone | `addition`, `lookup` | 275,885,782,056,942 ns = 3.193 d | 1,184,698 | 11,603,432, 3,167,980 | 47.7% |
| **A** | all three | 230,201,992,095,578 ns = **2.664 d** | 1,184,698 | 3,346,692,724, 11,603,432, 3,167,980 | **58.0%** |

All are `RESOURCE_VALIDATED`; the premise figures are `conditional_on_premises`. The shares are `premise_attribution`'s, against the paper's 12.07 h. C on the 1.2 M machine with 1,550 decoders is the same: 5.644 d, 1,100,791 qubits.

**The split.**
- **C − A = 2.980 d,** the premises' share: the authors' to demonstrate. Alone, the surgery step gives 1.356 d and the operation costs 2.451 d; the savings do not add.
- **A − P = 2.161 d,** the residual, against the paper's 0.503 d. It is named:
  - the constructions the premises cannot reach: loop 1's inline lookup, the paper's largest, and every phaseup, all inline;
  - our steps' extra additions (three per step of loop 4 and of unloop 3, against the tallies' 1.5 and 2.5);
  - the cold-storage streaming the paper leaves to future work (item 15);
  - the rest of our schedule and maintenance.
- **The raise's effect on C: 0.262 d** (ours, declared). C on the stored premise machine with the same headroom is 510,299,656,074,194 ns = 5.906 d, 1,053,667 qubits, the round-7 C exactly; on the raised machine it is 5.644 d.

**Expected time** (`export_hierarchy --expected-attempts --system-runtime`, nine useful samples):

| Figure | Λ | Success per useful sample | Expected time |
|---|---:|---:|---:|
| the paper's | | 0.913 | 4.96 d |
| C, stored machine | 0.910 | 0.372 | 142.8 d |
| C, raised machine | 0.870 | 0.388 | 131.1 d |
| A, raised machine | 0.414 | 0.612 | 39.2 d |

**A on the stored machine stays refused.** `CAPACITY_NOT_ADMITTED`: it needs 1,184,698 qubits against 1,054,000, with 1,738 decoders against 1,550. That refusal is the finding.

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1054k_premise.machine` | the strict point's machine with `spec premise.bridged_measure`, `spec premise.addition` and `spec premise.lookup`, in the canonical order `derive-contracts` reads (the premises after the factory contracts) | `9f92dc8ef476612a603460b9a09880df` |
| `local_q1200k_d1800_premise.machine` | the same with `qubits: 1200000` and `decoders: 1800` (ours, phase 3) | `f8a81675c037c742df7c900c3255c8fd` |
