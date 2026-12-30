# Gidney2025: faithfulness ledger

[Paper guide](../../README.md) · [Resource results](../README.md) · [Gap attribution](GAP_ATTRIBUTION.md)

What the audit takes from the paper, what it assumes where the paper is silent, and where the two differ. A refusal by the
VM, or a longer runtime, says something about the paper only if the program, the machine and the compilation follow the
paper; this page is the list of where they do.

Every figure is of the installed result, 6.750 days on 1,054,000 qubits ([machine, inputs and
verdict](../Inputs/Standard/README.md)), unless a row says otherwise. `l.N` is line N of the paper's LaTeX source,
`main.tex` of [arXiv 2505.15917](https://arxiv.org/abs/2505.15917). The yoked code is that of
[arXiv 2312.04522](https://arxiv.org/abs/2312.04522).

## Status of each layer

| Step | Checked by | Status |
|---|---|---|
| `.prog` against its specification | Lean, through the contracts of its gadgets ([semantic guide](../../Semantic/README.md)) | Proved, under the paper's Assumption 2. All 65 conjuncts of the top `requires` are proved at the RSA-2048 instance. `gidneyAddMeasured` and `addConstMeasured` have no `spec`; the top program does not call them |
| `.prog` → `.qppm` | Lean: the installed file is the output of the pass chain, and its printed specification follows from the source's ([compilation](../../Semantic/Compilation/README.md)) | Proved |
| `.qppm` → `.qec` | The pass chain, with Lean-proved passes ([Compile/Passes](../../../../Compile/Passes/README.md)) | Not verified end to end, and `prepare_qec` prints so: `when !` with `\|AutoCCZ>` and `reset-read` have no Lean rule at this step, and the check of a printed file with several code families is not run |
| `.qec` → `.sysprog` | The staged compiler's own checks | Checked, not proved |
| `.sysprog` on the machine | The resource VM in strict mode (`--require-specs`) | `RESOURCE_VALIDATED` |

## Headline comparison

| Quantity | Paper | Audit | Ratio |
|---|---|---|---:|
| Physical qubits | 897,864 (l.1168–1174) | 1,053,667 at the peak | 1.17 |
| Logical qubits | 1,409 at the peak, under 1,600 with idle hot patches (l.1151, l.1163, l.1167) | 1,695: 1,280 cold and 415 hot | — |
| Toffolis per run | 709,068,218: 6.5·10⁹ per factoring (l.1191) over 9.2 runs | 782,383,382 | 1.10 |
| Time of one run | 12.07 h (l.1215) | 162.0 h | 13.4 |
| Expected runs | 9.2 | at most 27.53, for nine useful samples (Lean) | — |
| Expected time | less than a week; 4.96 d with the paper's own success estimate | 185.7 d | 37.4 |

The [runtime hierarchy](../Runtime/README.md) splits the last ratio by layer, the [gap attribution](GAP_ATTRIBUTION.md)
by operation, region and register.

## Program

| Item | Paper | Audit | |
|---|---|---|---|
| Parameters | n = 2048, s = 8, ℓ = 21, w₁ = 6, w₃ = 3, w₄ = 5, f = 33, m = 1280 (l.1163) | The same | Faithful |
| Residue system | 21-bit primes; the symbolic count is 20,806 | 20,980 certified primes with L ≥ N²¹⁴ and the paper's bound on the deviation of L ([instance](../Inputs/Instance/README.md)) | Faithful |
| Modulus | Any RSA modulus | A parameter; the laws of the modulus, the bases and the tables are `requires` clauses | Faithful |
| Phase gradient | Width not stated | 32 bits, on the blocks of the discrete-log register, which hold \|0⟩ when it is prepared | Assumption |
| Registers | Reused from loop to loop | Each register keeps its own blocks for the whole run, three per bit of an arithmetic register | Differs ([gaps](#not-in-the-compiled-program)) |
| Success of a run | Assumption 2, supported numerically (l.785–792) | `Assumption2`, stated on the ideal masked state, is a named hypothesis of the theorems; the loss of the approximate readout and the numeric margin are proved | Paper's assumption |

## Machine

The field-by-field derivation is in [Inputs/Paper](../Inputs/Paper/README.md); the installed machine follows the standard of the
seven audits ([Inputs/Standard](../Inputs/Standard/README.md)).

| Field | Paper | Audit | |
|---|---|---|---|
| Surface code cycle | 1 µs (l.1223) | Gate, readout and reset times that add up to 1 µs; a round of a hot block takes 1,075 ns as compiled, a round of a yoked block 21,325 ns | Faithful times, longer rounds |
| Hot patch | d = 25, 2(d+1)² = 1,352 qubits with spacing (l.1161–1162) | 625 data and 624 measure qubits; workspace is requested separately | Finer accounting |
| Cold storage | 430 qubits per logical qubit, a 2D parity check over d = 11 patches (l.1135–1149, l.1163) | Seven blocks `[[34969,194,44]]` with the workspace of the outer checks; 488,208 qubits, 381 for each of the 1,280 qubits stored | Faithful code, own accounting |
| CCZ factories | Six, 3 × 4 patches each, 150 µs per state (l.1166, l.1185–1189) | Six; a factory's workspace is the nine tiles its output does not occupy, 12,168 qubits | Faithful; the internals are a contract |
| Resource states | CCZ states with corrections applied later (l.1346) | `\|AutoCCZ>` with the same workspace and latency; `\|Y+>` and `\|T>` from a one-patch factory at 23 µs | Assumption |
| Reaction time | 10 µs for every operation (l.1223) | 9,450 ns and the time to read a job's bits at 624 bits/µs; at most 10 rounds a job; 1,537 decoders | Assumption |
| Routing | Not modelled | 100 ns a route, 121,680 qubits/µs from the area of the paper's routing corridors | Assumption |

## Toffoli count

The VM's count is the source program's, exactly. For each prime the program takes 37,289 CCZ-type states, and 60,162 outside
the prime loop:

```math
20{,}980\cdot 37{,}289+60{,}162=782{,}383{,}382 .
```

| Subroutine | Iterations | Audit, each | Paper, each | Audit | Paper's model, same primes |
|---|---:|---:|---:|---:|---:|
| loop 1, with the final window pass | 4,489,934 | 88 | 88 | 395,114,192 | 395,114,192 |
| loop 2 and its inverse | 41,960 | 561 | 561 | 23,539,560 | 23,539,560 |
| loop 3, startup | 20,980 | 57 | 57 | 1,195,860 | 1,195,860 |
| loop 3, body | 734,300 | 99 | 97 | 72,695,700 | 71,227,100 |
| loop 4 | 104,900 | 157 | 124 | 16,469,300 | 13,007,600 |
| unloop 3, body | 1,468,600 | 186 | 143.5 | 273,159,600 | 210,744,100 |
| unloop 3, cleanup | 20,980 | 8 | 8 | 167,840 | 167,840 |
| vent clearing after loop 1 | 214 | 8 | 8 | 1,712 | 1,712 |
| Fourier readout additions | 1,278 | 31 | — | 39,618 | 0 |
| **Total for one run** | | | | **782,383,382** | **714,997,964** |

The paper's figures per iteration are those of its cost model (`FormalRV/Shor/Program/Gidney2025PaperCost.lean`, `rowsOf`).
The 73,315,164 above the paper's 709,068,218 are:

- **5,929,746 (0.8%), the number of primes.** The paper's table uses 20,806, which counts every prime as a full 21 bits.
- **61,156,700 (8.6%), a bound in place of an expectation.** Loop 4 and unloop 3 run a second lookup and a comparison when a
  measured bit asks for it. The paper counts that correction at its expected half; the program and the VM reserve it as
  always taken.
- **6,189,100 (0.9%), one more bit.** The ℓ-bit modular adders run on ℓ + 1 qubits.
- **39,618, the additions of the Fourier readout**, which the paper's table does not have.

With each correction at one half the program takes 721,226,682 Toffolis, 0.9% above the paper's model for the same primes.
At the earlier instance of 21,640 primes, which the [gap attribution](GAP_ATTRIBUTION.md) takes apart, the same formula gives
806,994,122.

## Where the time goes

The time of one prime, from the contracts the VM checked, against the paper's model (2 ms an addition, 2 ms a lookup, 1 ms a
phaseup; l.1192–1215):

| Loop | Audit | Paper's model | Ratio |
|---|---:|---:|---:|
| loop 1 | 14.280 s | 0.856 s | 16.7 |
| loop 2 | 0.462 s | 0.044 s | 10.5 |
| loop 3 | 2.182 s | 0.212 s | 10.3 |
| loop 4 | 0.625 s | 0.045 s | 13.9 |
| unloop 3 | 9.826 s | 0.631 s | 15.6 |
| unloop 2 | 0.421 s | 0.044 s | 9.6 |
| **one prime** | **27.795 s** | **1.832 s** | **15.2** |

The ratio is that of the operations: an addition of the widest register takes 20.28 ms (`gidneyAddNoCarry`), a lookup 35.16 ms
(`lookupPP`), against at most 2 ms each. The paper's stated 12.07 h is above the 10.59 h its own table gives, so the ratio for a
run is smaller than for a prime.

## Where the qubits go

| Region | Paper (l.1166–1174) | Audit, at the peak | Difference |
|---|---:|---:|---:|
| Hot storage | 131 × 1,352 = 177,112 | 415 × 1,249 = 518,335 | +341,223 |
| Cold storage | 1,280 × 430 = 550,400 | 7 × 69,744 = 488,208 | −62,192 |
| Factories and workspace | 126 × 1,352 = 170,352 | 47,124 | −123,228 |
| **Total** | **897,864** | **1,053,667** | **+155,803** |

The hot registers are the whole excess. Without the workspace of the outer checks the program fits the paper's 1,000,000 qubits
at 994,486 ([point](../Inputs/PaperMachine_q1M/README.md)).

## Gaps by source

### Left open or not priced by the paper

- **G-stream: moving the exponent between cold and hot storage.** The paper names this as its worry and leaves the workload to
  future work (l.1176–1180). The program copies exponent qubits out of the yoked blocks by surgery that measures their inner
  checks in every round. The outer checks keep their period of 4,444 rounds, the paper's assumption for an idle block, applied
  here to a block that is being read.
- **Routing.** The paper gives its area and no bandwidth. It is the service closest to its limit here: 121,200 of 121,680
  qubits/µs, of which the background rounds of the yoked blocks reserve 92,400.
- **Decoding.** One reaction time of 10 µs for every operation states neither a number of decoders nor their input bandwidth, and
  says nothing of a yoked block under surgery. The compiled program reserves 1,486 decoders and decodes such a block patch by
  patch.
- **The Fourier readout.** Its additions and the preparation of the phase gradient are not in the paper's table. Together they take
  under a minute of a run.
- **Three figures that do not follow from the paper's formulas**: the runtime, the peak of logical qubits and the hot patches
  ([list](GAP_ATTRIBUTION.md#5-figures-of-the-paper-that-do-not-follow-from-its-formulas)). None changes a conclusion.

### Stated by the paper, hard to realize in a complete stack

- **One Toffoli every 25 µs.** The paper prices an addition as one CCZ state per surgery step, supplied by six factories in turn
  (l.1192). In a compiled adder cell the state is requested, consumed, and followed by the CNOTs of the carry, each a surgery of
  its own; the cell takes 437 µs.
- **Corrections folded into later measurements.** The paper teleports the ANDs of a lookup without correcting them and lets the
  corrections wander into the classical control (l.1509–1518, l.1558–1559). That needs a compiler that rewrites later
  measurements across gadget boundaries, and a proof that the rewriting is right.
- **The error budget of a 12-hour run.** Distance 25 is chosen for 6.9·10¹³ logical-qubit rounds at 10⁻¹⁵ (l.1155–1160). A
  run of 6.750 days has more: the fault budget is Λ ≤ 1.0397, and a run is a useful sample with probability at least 0.3270
  in place of 0.913 (`g25_budget`, `g25_value_useful`).

### Not in the compiled program

- **Registers allocated for each loop.** The paper keeps 131 hot patches; the program keeps 415 blocks, because a register holds
  its blocks for the whole run ([register by register](GAP_ATTRIBUTION.md#4-logical-qubits)).
- **ANDs that wander, and a carry computed by the surgery that consumes the state.** The compiled cell corrects each AND in place
  and applies the carry's CNOTs one after another.
- **Adder cells that overlap.** The compiler can overlap them, but only the VM's mode `--memory-tails` admits the result, at 6.65
  days ([point](../Inputs/Counterfactual_q1054k_guard_windows/README.md)). Strict mode refuses that mode.
- **One merged patch for a merge.** A merge here measures its product 25 times through a cat state and then runs the blocks' 25
  rounds. The merged-round construction exists (`merge-windows`) and does not shorten this program ([measurement](GAP_ATTRIBUTION.md#29-merged-surgery-rounds-and-the-decoder-model-measured-2026-10-10)).

## What the figures rest on

- **Assumption 2** of the paper, for the success of a run, and independent faults at the paper's rates (10⁻¹⁵ per logical qubit
  and round, 10⁻¹² per CCZ-type state).
- **The printed error bound.** The compiled program differs from the ideal one by at most `E + 2·(pL·N_L + pT·N_T + pI·N_I)` in
  trace norm: `E` is the certified Clifford+T synthesis of the phase gradient, the only rotations synthesized, and the rest
  counts fault locations.
- **Bounds over all tables and records.** Table entries are ranges and every guarded correction is reserved as taken, so runtime,
  peak and services are upper bounds for this schedule, not the shortest schedule.
- **Compiler options without a Lean statement**, checked by the compiler or the VM: `reset-read` and `merge-phase` in the encoded
  step; `frame-order`, `heavy-route`, `cell-decode`, `late-prep`, `wide-loops` and `guard-windows` in the scheduler
  ([scheduler passes](../../../../../docs/design/QEC_TO_SYS_PASSES.md)).
- **When a merge's outcome is known.** The compiled program reads it from the cat-state records, before the data syndrome of the
  same blocks is decoded. A decoder that corrects the outcome with that syndrome would add about 35 µs to a merge step on this
  decoder model. The VM checks times and services, not what a decoder can infer.
- **What the VM reports and does not refuse**: two-qubit gates without a route of their own (`gate_without_route`), reads before a
  decode ends, and at most 1,021,380,997 source records whose write it cannot show to come first
  ([verdict](../Inputs/Standard/vm.json)).
