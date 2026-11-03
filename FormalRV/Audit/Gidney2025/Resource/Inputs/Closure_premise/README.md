# Machine with the paper's premises declared (draft, gap attribution phase 1)

[Strict point](../Strict_q1054k_shares/README.md) · [Gap attribution method](../../../../../../docs/maintenance/CLOSURE_SPLIT_2026-11-02.md) · [Premise layer](../../../../../../docs/design/PREMISE_LAYER.md) · [Faithfulness ledger](../../Reports/FAITHFULNESS_LEDGER.md) · [Gap attribution, 2026-10-09](../../Reports/GAP_ATTRIBUTION.md)

This is the strict point's machine ([`../Strict_q1054k_shares/local_q1054k.machine`](../Strict_q1054k_shares/README.md)) with one premise declared, `spec premise.bridged_measure`. A figure compiled with `qec_sys_staged --opt premise=bridged_measure` is conditional on that premise. The audited figure is the one without it.

This is a draft for figure A of the owner's gap attribution (3 November 2026). Nothing on this machine has been run at the paper point.

The paper's source (`Library/2505.15917`) is not on the machine that wrote this. The line numbers below are the ones the audit recorded (the faithfulness ledger, the gap attribution of 2026-10-09, [`../Paper/README.md`](../Paper/README.md)); they were not checked again.

## Inventory: what the paper relies on without demonstrating, for runtime or qubits

Classes:
- (a) already a value of the stored machine;
- (b) an existing premise kind;
- (c) a new premise kind is needed;
- (d) the paper states no cost, so it cannot be priced.

| # | The paper's claim | Line | Stated cost | Class | Where it stands |
|---|---|---|---|---|---|
| 1 | Six magic state factories, each 3 × 4 hot patches | l.1166, l.1171 | 6 factories of 16,224 qubits | (a) | `factories: 6`; `factory_ccz` workspace 12,168, with its three output blocks requested by the listing |
| 2 | A CCZ state takes 114.7 rounds, rounded up to 150 | l.1185–1189 | 150 µs | (a) | `factory_ccz` and `factory_autoccz` `latency: 150000 ns` |
| 3 | The factories run continuously, one state every 25 µs, so a pipelined adder never waits | l.1192 | a 25 µs supply period | (a), with the supply rule | F27: on [`../Closure_supply/`](../Closure_supply/README.md) the compile gives 6.978 d, and the VM refuses at 1,153,445 qubits against 1,054,000. It is the supply rule's claim, not a premise's |
| 4 | One lattice-surgery step at d = 25 is 25 µs: the merged patch's seam checks are measured in its own d rounds of the 1 µs cycle | l.1192, l.1223 | 25 µs a surgery step | **(b)** `bridged_measure`, latency 25 µs | F22, below. Ours: a merge is d rounds of a 1,325 ns round with its cat contacts (1,175 ns without), plus its extraction, decode and split |
| 5 | The 1 µs code cycle; d = 25 hot patches of 2(d + 1)² qubits | l.1161–1162, l.1223 | 1 µs | (a) | 4 × 50 + 550 + 250 ns; `Surface [[625,1,25]]` |
| 6 | A control system reaction time of 10 µs | l.91, l.1223 | 10 µs | (a) | `decoder_latency_ns: 10000`; our syndrome transfer and the queueing for a decoder come on top (F31) |
| 7 | A cultivated T state costs 30,000 qubit-rounds at 10⁻⁷ | l.1183 | 30,000 qubit-rounds | (a) | `spec factory`, 23,000 ns on 1,352 qubits (ours, from the claim) |
| 8 | Phase-gradient T states at 10⁻⁷/4, with four neighbour patches | l.1650–1651, l.1663 | none apart | (a) | served as item 7, so understated ([`../Paper/README.md`](../Paper/README.md)) |
| 9 | A 32-bit addition is at most 2 ms: 32 CCZ states at 25 µs, doubled for the uncompute, rounded up | l.1195–1201 | 2 ms | **(c)** an operation premise | ours 67.7 ms at the point of 2026-10-09 (GAP_ATTRIBUTION §2.5) |
| 10 | A lookup of 6 address bits is at most 2 ms: 63 surgery layers of 25 µs | l.1203–1207 | 2 ms | **(c)** | ours 160.3 ms |
| 11 | A phaseup of 6 address bits is at most 1 ms | l.1209–1212 | 1 ms | **(c)** | ours 30.1 ms on average |
| 12 | The adder cell (one AND, three CNOTs) fits one 25 µs period. Its Clifford gates fold into the AND's measured Pauli products (the adder identity's three Z-parity products) | l.1192, l.1329–1338, l.1500 | 25 µs a cell | the folding is specified, so it is ours; the period is items 4 and 9 | `carry-fold` builds the folding; at the paper point C4 refuses it with `frame-order` (lane mac round 7) |
| 13 | Clifford corrections teleported into Pauli products and applied after the operation, "rather than in a reaction limited fashion" | l.1509–1518, l.1558–1559, l.1346 | none on the path | specified, so ours | built: `\|AutoCCZ>` fix-ups as readout bases chosen after the decode (S-ACCX), `software-frames`. The rest is ours: a guard priced as taken (F32, a VM design limit) |
| 14 | Delayed-choice routing qubits for those corrections, not tallied as a factory | l.1346–1349 | no qubits | (d) | ours: `factory_autoccz`'s six routing tiles |
| 15 | Streaming the exponent from cold to hot storage during loop 1 | l.1176–1180 | none ("future work") | (d) | G-stream. Ours, 10.377 s a prime (9.1%) at the point of 2026-10-09 |
| 16 | Yoked-surface cold storage, 430 qubits a logical including workspace (arXiv 2312.04522) | l.1166–1174 | qubits a logical | (a) | the `YokedSurface2D_d11_w16_ws` code and its maintenance (`spec inputs.maintenance@…`, outer period 94.77 ms). Our outer checks are under-counted (GAP_ATTRIBUTION §3.3) |
| 17 | The board: 897,864 qubits, reported as under one million | l.1168–1176 | 897,864 | (a) | `PaperMachine_q1M` (1,000,000); the strict point needs 1,054,000 (attributed by region, GAP_ATTRIBUTION §3) |
| 18 | At most 1,409 active logical qubits, registers reused between loops | l.1151, l.1163, l.1167 | 1,409 | (d) for the premise layer | a count without its layout; no premise kind can lower qubits. `compact-layout` (F29) is ours |
| 19 | Routing between patches | not stated | none | (d) | ours: 100 ns a route, 121,680 qubits/µs |
| 20 | Decoders: the paper states a reaction time, not a count | l.1223 | none | (d) | ours: 1,550 decoders |
| 21 | n − 1 Toffolis for an n-bit addition, while its F08 reads a carry-out this count leaves out | ledger G25 F09 (line not recorded) | n − 1 | (d) | authors' gap: an inconsistent count, not a construction |
| 22 | The last carry CNOT absorbed at fixed weight | ledger G25 F15 (line not recorded) | none | (d) | authors' gap: no construction does it |
| 23 | Assumption 2; 9.2 shots for 9 samples; the linear count 1 − S − ε/S | l.785–792 | 9.2 shots | expected time only, not a System premise | granted as hypotheses in the success hierarchy (`PaperPointMultiRun`); F35's step does not follow (`linear_count_not_implied_at_point`) |
| 24 | 10⁻¹⁵ logical error per logical-qubit round at d = 25 | l.1155–1160 | the rate | (a) for the hierarchy | expected time only: the hierarchy's rates |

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

**The gadget mapping (a draft, to be checked against the paper's `tbl:subroutine-tallies`, l.1075, once its source is on this machine):**

| Paper's operation | Claim | Our gadgets | Status |
|---|---|---|---|
| addition, at most 2 ms | l.1195–1201 | `gidneyModAddSub` (the modular additions of loops 3 and 4); `gidneyAddNoCarry` | `gidneyModAddSub` lowers. `gidneyAddNoCarry` is refused at the small point: the generic `addConstNoCarry` calls it with a symbolic W. Its copies would have to be named instead |
| lookup, at most 2 ms | l.1203–1207 | `lookupPP` and its copies (`lookupPP__s…`, `lookupPP__pending__…`) | lowers |
| phaseup, at most 1 ms | l.1209–1212 | not identified | `gUnloop3HalfA` and `gUnloop3HalfB` are whole halves of unloop 3 (28 ms at the small point), not one phaseup; the phaseup is part of their power-product release |

**The declared values.** Latency is the paper's claim. Workspace is our gadget's printed qubits at the point (ours: the paper gives the operation's time, not its space). Services are 0, as for item 4. The paper-point machine gets these declarations in phase 2, with the workspace read from the paper-point compile; this draft machine has only `bridged_measure`.

## Small point (3 November 2026, `gOnePrime(0)`)

The small point is one prime at P = 1, m = 4, D = 5, f = 4, d = 25. It uses the cold `.qec` of lane mac's F29 run without `compact-layout` and the round-7 small-point recipe with `factory-supply`. The machine is that point's supply machine with `spec premise.bridged_measure` appended; for the call premises, also `spec premise.add_op` (2 ms, workspace 35,738) and `spec premise.lookup_op` (2 ms, workspace 46,430).

Compiler: `closure/missing-features` 7912a1f15 with the shared batch r10. VM `070b95d3`, `--require-specs`. Under 2 GB throughout.

| Figure | Premises | Runtime | Peak qubits | Executions |
|---|---|---:|---:|---:|
| audited (the premise machines without the option) | none | 37,196,427 ns | 369,032 | |
| `--opt premise=bridged_measure` (143 constructions) | `bridged_measure` | 27,878,254 ns | 388,226 | 721 |
| `--opt premise=bridged_measure@Surface` | the same; the small point has only the `Surface` code | 27,878,254 ns | 388,226 | 721 |
| `premise=add_op:gidneyModAddSub`, `premise=lookup_op:lookupPP` (draft mapping) | `add_op`, `lookup_op` | 40,072,811 ns | 382,432 | 2, 5 |

- **#35 is fixed** (shared batch r10). The compiler under-counted a presence loop of an enclosing loop's index (`p/2^k%2` over the five targets of a fan-out merge in `prepMaskedP__s5`). The VM's compressed walk charges that loop at every index; the compiler, walking each trip at its own index, charged it only where the bit was 1. The merge the premise removed had hidden it.
- **The VM refused the call premises until the compiler charged each premise's workspace and latency in its contracts.** It now does.
- The call premises are slower here: the paper's 2 ms is for a 32-bit addition and a 6-bit lookup, while this point's are 4 and 5 bits wide. At the paper point the same claim is far below ours (GAP_ATTRIBUTION §2.5: 67.7 and 160.3 ms).

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1054k_premise.machine` | the strict point's machine with `spec premise.bridged_measure` | `5680568352db45623b9fad7fc09c3df9` |
