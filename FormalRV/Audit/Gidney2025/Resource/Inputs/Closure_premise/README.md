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

**Before phase 2 the lowering needs a restriction (a compiler-only change).** `premise=bridged_measure` replaces every merge on two or more blocks. Here that includes the merges with the yoked cold blocks (the stream-in and stream-out of loop 1, the lookups' cold reads). Their cost is item 15, which the paper does not state. Pricing them at item 4's claim would be a stand-in, so phase 2 should grant the premise only to merges whose blocks are all of one named code. One way is an option `premise=bridged_measure@Surface`:
- `Sysc_expand` checks each factor's code before it lowers the merge;
- `Sysc_listing` and `Sysc_keep` are unchanged, since the premised merges are still keyed by name;
- the VM needs no change, since it charges what the machine declares.

It needs a unit case in `compiler/test/` and a row in `docs/design/PREMISE_LAYER.md`. The change will be announced in #27 first.

## The new kind items 9–11 need (class c): a sketch, not built

| Kind | Replaces | Writes | For |
|---|---|---|---|
| `call` (an operation premise) | one call of a named gadget, and of each copy of it (`Code_layout.clone_origin`: `__s`, `__cf` and residue copies): the callee's body is not expanded for that call | the call's output records, at the premise's end | items 9–11: the paper's operation costs. Candidate mapping: `gidneyAddNoCarry` and `gidneyModAddSub` (addition, 2 ms), `lookupPP` (lookup, 2 ms), the phaseups of `gUnloop3HalfA` and `gUnloop3HalfB` (1 ms). The mapping is to be confirmed against `tbl:subroutine-tallies` (l.1075) |

- **The option.** `--opt premise=NAME:GADGET`, with `spec premise.NAME` declared as now (letters, digits, `_`).
- **What the operation holds.** The callee's footprint: its data blocks, as the call's arguments place them, and its ancilla range from its printed contract.
- **The declared values.** Workspace is the callee's own printed qubits (ours: the paper gives the operation's time, not its space). Services are 0, as item 4.
- **What stays ours.** The blocks' background maintenance (`reserve-maintenance`), and every statement of the caller around the call.
- **Shared files:**
  - `compiler/lib/qec_to_sys/sysc_expand.ml` (`premise_kinds`, the call's lowering, `premised` with a `call:NAME` key);
  - `compiler/lib/qec_to_sys/sysc_listing.ml` (L2 takes no demand from the replaced body; L3 counts the records at the premise's end);
  - `compiler/lib/qec_to_sys/sysc_keep.ml` (K6 keys it as now);
  - `compiler/bin/qec_sys_staged.ml` (the `NAME:GADGET` form);
  - a unit test `compiler/test/premise_call.ml`, and `docs/design/PREMISE_LAYER.md`.
- **No VM change.** Its premise rule is generic.

The kind grants the paper's operation-level claim as stated, so the residual A − P is what the paper's own model leaves out: items 15 and 18–22 and our other statements. It is not built. Like any shared change, it waits for its announcement in #27.

## Small point (3 November 2026, `gOnePrime(0)`)

The small point is one prime at P = 1, m = 4, D = 5, f = 4, d = 25. It uses the cold `.qec` of lane mac's F29 run without `compact-layout` and the round-7 small-point recipe with `factory-supply`. The machine is that point's supply machine with the same `spec premise.bridged_measure` appended. VM `4323ff7e`, `--require-specs`; under 2 GB throughout.

| Figure | Premise | Runtime | Peak qubits |
|---|---|---:|---:|
| audited, the premise machine without the option | none | 37,196,427 ns | 369,032 |
| with `--opt premise=bridged_measure` (143 constructions lowered) | `bridged_measure` | the VM refuses: `GADGET_BUDGET` | |

- The premise machine without the option gives the audited small point exactly, the same figures as on the machine without the declaration.
- With the premise, the compile passes, but the VM refuses `prepMaskedP__s5`: a qubit reservation of 17,694 against its printed 15,198. The compiler's derived contract under the premise understates the gadget's qubits.
- In that gadget the premise holds its two blocks from 899 ns to 25,899 ns, and 3,900 more ancillas are requested at 24,283 ns, inside that window. The cause is not located yet ([#35](https://github.com/yezhuoyang/FormalRV/issues/35)).
- A printed contract the VM refuses is a defect of the compiler's premise lowering in shared code, not of the premise's value. Until it is fixed there is no small-point figure with the premise.

| File | What it is | md5 (LF) |
|---|---|---|
| `local_q1054k_premise.machine` | the strict point's machine with `spec premise.bridged_measure` | `5680568352db45623b9fad7fc09c3df9` |
