# Vanilla Shor on the Gidney–Ekerå machine: resource findings

[Guide](../README.md) · [Inputs](Inputs/README.md) · [Semantic proofs](../Semantic/README.md) · [Gidney–Ekerå findings](../../GidneyEkera2021/Resource/README.md)

**The question.** Take the architecture of Gidney and Ekerå's 2021 estimate unchanged: the distance-27
surface code, lattice surgery, AutoCCZ factories, the same compiler passes and the same machine file.
Replace only the algorithm by textbook Shor: one controlled modular multiplication per exponent bit,
schoolbook modular addition by ripple carry, no windows, no lookups, no runways. What does the same
pipeline say?

**The answer so far.** Textbook Shor needs about 580 times more Toffolis, does not fit on the paper's
machine, and cannot finish at distance 27. Whatever the schedule, one run takes at least 77 days for its
magic states alone, and at least 370 days in our surgery model because every gate hangs on one control
qubit. In those 77 days the paper's own error law already expects 75 logical failures. The timed schedule
and the VM's verdict are not measured yet ([status](#status-of-each-stage)).

## The two algorithms on one architecture

| | Gidney–Ekerå 2021 | Vanilla Shor | Ratio | Kind of evidence |
|---|---:|---:|---:|---|
| Toffolis | 2.715 × 10⁹ | at most 1.582 × 10¹² | 583 | Vanilla: Lean theorem on the parsed source; Gidney–Ekerå: count bound to its source |
| Modular additions | 506,616 lookup additions | 16,785,408 controlled additions | 33 | loop counts of the sources |
| Toffolis per addition | about 5,360 | at most 94,257 | 17.6 | count of the lowered gadget |
| Logical qubits kept alive | 9,493 | 16,391 declared, 12,299 touched | 1.73 (1.30) | the programs' registers |
| On the paper's title machine | compiles | the register alone exceeds it | | machine file, compiler rule |
| Time floor from magic-state supply (28 factories) | 3.64 h | 76.8 to 88.3 d | 507 to 583 | calculation, any schedule |
| Time floor from the control wire | no such wire | 370 d | | calculation, any schedule in our surgery model |
| The paper's rate, one Toffoli per reaction time | 5.05 h (the paper's model) | 183 d | 870 | calculation, not a schedule |
| Expected logical failures in that time, paper's law at distance 27 | 0.18 | 195 | | calculation |
| Compiled schedule on the machine | 13.62 d, compiler-checked | not measured yet | | staged compiler |
| VM verdict | pending | not measured yet | | independent VM |

Gidney–Ekerå's figures are those of [its findings](../../GidneyEkera2021/Resource/README.md). "Calculation"
means arithmetic on proved counts, on the text of the code-level stage and on the machine file. It is not
an executed listing and not a VM verdict.

## Why textbook Shor is so much larger

The program is the source the [Vanilla proofs](../Semantic/README.md) bind
([`Shor.prog`](../../../Examples/Shor/Shor.prog)), at the [RSA-2048 point](Inputs/README.md): 4,096 exponent
qubits, 2,049-bit arithmetic.

| Level | What it runs | Toffolis, every constant bit set |
|---|---|---:|
| Controlled adder cell (`MAJ`, `UMA` or the inverse `MAJ` under a control) | a controlled CNOT is a Toffoli; a controlled Toffoli is three Toffolis and one scratch qubit | 5 |
| Controlled ripple chain | 2,049 cells | 10,245 |
| Controlled load of a constant | one controlled CNOT per set bit | up to 2,049 |
| Controlled modular addition | add, compare, subtract, uncompute the comparison: 8 chains, 6 loads, 3 single gates | 46·bits + 3 = 94,257 |
| Controlled multiplication by a constant | 2,049 additions | 193,132,593 |
| Controlled in-place modular multiplication | two of them, a controlled swap and two register reversals | 386,283,627 |
| Program | 4,096 of them | 1,582,217,736,192 |

The total is the Lean theorem `shCEfree_ceil_rsa`
([`Papers.lean`](Logical/SystemBounds/Papers.lean)): an upper bound on the cost of the parsed program
after its controls are eliminated, proved at an RSA-2048-shaped point (the same `m`, `bits` and `rec`;
N = 2²⁰⁴⁷ + 1). The bound takes the larger arm of every branch on a constant's bit, so it does not depend
on N or on the base. With no constant bit set the same evaluator gives 1,375,857,930,240
(`shCEfree_floorR_rsa`); the theorem that makes this value a lower bound is proved for the program before
control elimination only. The compiler and the VM charge the upper figure: both treat a constant
`a^(2^k) mod N` as an unknown number below N.

Gidney–Ekerå's program runs 33 times fewer additions (windows of 5 + 5 bits) and each costs 17.6 times
fewer Toffolis (one ripple pass over runway pieces and a table lookup, against four controlled passes of
five Toffolis per bit).

## Three limits that no schedule removes

**1. The paper's machine cannot hold the register.** The title machine has 12,276 tiles, with one decoder
each. Keeping one idle logical qubit alive at distance 27 takes one decoder, 704 gates in flight,
1,456 bits/µs of classical bandwidth and 2,912 ancilla qubits/µs (the compiler's maintenance rule; the same
figures as in Gidney–Ekerå's listing).

| Capacity of the title machine | Has | 16,391 declared qubits need | 12,299 touched qubits need |
|---|---:|---:|---:|
| Decoders | 12,276 | 16,391 | 12,299 |
| Gates in flight | 8,936,928 | 11,539,264 | 8,658,496 |
| Classical bandwidth, bits/µs | 17,873,856 | 23,865,296 | 17,907,344 |
| Ancilla bandwidth, qubits/µs | 35,747,712 | 47,730,592 | 35,814,688 |
| Qubits | 19,248,768 | 23,881,687 | 17,919,643 |

Even the 12,299 qubits that the algorithm touches need more decoders, classical bandwidth and ancilla
supply than the whole machine has, before one gate is applied and before one factory runs. The timed study
therefore uses [`register_tiles.machine`](Inputs/README.md): the title machine plus one tile for each
logical qubit beyond Gidney–Ekerå's, 30,064,832 qubits.

**2. Magic states.** Each Toffoli consumes one AutoCCZ state. The 28 factories deliver one state per
135 µs each, so the 1.582 × 10¹² Toffolis that the listing charges take at least **88.3 days**, and the
1.376 × 10¹² that remain if no constant bit is set take 76.8 days.
The same calculation gives Gidney–Ekerå's program 3.64 hours (2.715 × 10⁹ states).

**3. One control wire.** Under `ctrl j:` every gate of a modular multiplication is controlled on one
logical qubit. In the code-level stage, each controlled adder cell holds four lattice-surgery merges on
that qubit (`Z[__cw]` with a port of an AutoCCZ state), each of 27 rounds
([`!ctl!MAJ.qec`](../Vanilla.qec)). One patch takes one merge at a time. The eight ripple chains of one
controlled addition therefore keep the control wire busy for 65,568 merges, 1.90 seconds, and the program's
16,785,408 additions for at least **370 days**, with unlimited factories, decoders and routing. A
Gidney–Ekerå lookup addition takes 36 ms in the paper's model and 2.285 s compiled, table lookup included.

The paper's rate, one Toffoli per 10 µs reaction time, would give 183 days. Limit 3 shows that this rate is
not available to textbook Shor: reaction-limited addition needs the Toffolis of consecutive adder cells to
overlap, and a single control qubit forbids it. The textbook circuit assumes that a control can be used
everywhere at once; on a surface-code machine that takes a fan-out the circuit never builds.

**What the limits do to the error budget.** The paper's law charges 10⁻¹⁵ per logical qubit per cycle at
distance 27. Over the 12,299 touched qubits alone, at our round of 1,075 ns, it expects 75.9 logical
failures in 76.8 days, 87 in 88.3 days and 365 in 370 days, against 0.18 for the paper's own 5.05 hours.
By the same law the 370-day floor needs distance 33 for fewer than one expected failure (0.45; distance 31
gives 4.2), and a distance-33 tile has 2,312 qubits instead of 1,568. So the algorithm decides the code
distance: a longer program needs a larger code, which is slower and larger again. An estimate that prices
time and success separately cannot show this.

## What the textbook circuit assumes without saying

Classes: **A** the algorithm as textbooks state it; **M** a number or rule of our machine model; **S** our
source program; **C** our compiler or VM.

### Time

| # | Assumption or gap | Class | Size | Evidence |
|---|---|---|---|---|
| T1 | A control qubit can drive every gate of a multiplication at once. On the machine it is one patch that takes one merge at a time | A | at least 370 d (limit 3) | `!ctl!MAJ.qec`, `!ctl!UMA.qec`, `!ctl!MAJinv.qec`: 4 merges on `__cw`, 5 on the scratch `__anc`, 27 rounds each |
| T2 | "Controlled-U" is a primitive. A controlled CNOT is a Toffoli; a controlled Toffoli is three Toffolis and a scratch qubit | A | 5 Toffolis per adder cell instead of 1 | the control-elimination pass (`ctrl_elim.ml`); its Lean twin `CtrlDescend.lean` |
| T3 | Modular addition by add, compare, subtract and uncompute, each a full ripple pass and its inverse | A | 8 chains per addition, 87% of its Toffolis | `cAddModN.prog` and its four callees |
| T4 | The constants `a^(2^k) mod N` and their shifts are free: 16,785,408 numbers of 2,049 bits, computed classically, and their bits decide which gates exist | A; C for the charge | the listing charges every bit as set: at most 13% of the Toffolis (12,294 of 94,257 per addition), about half of that on average | `prepMasked.prog`; limits and counts above |
| T5 | A Toffoli has unit cost: its magic state arrives when wanted | A; M for the size | 76.8 to 88.3 d on 28 factories (limit 2) | `paper_title.machine`: 28 factories, 135,000 ns |
| T6 | The inverse Fourier transform is coherent: 8,386,560 controlled rotations. Our lowering synthesizes those of depth at most 32 and leaves the deeper ones empty | S | not timed yet | `qftInv.prog`; `prepare_qec`: "depths 1-32; deeper requests are empty" |
| T7 | Route latency (100 ns), decoder bandwidth (728 bits/µs), frame-update time (40 ns), the split of the 1 µs cycle (a round is 1,075 ns) | M | as in the Gidney–Ekerå study | `paper_title.machine` |

### Space

| # | Assumption or gap | Class | Size | Evidence |
|---|---|---|---|---|
| Q1 | All 4,096 exponent qubits are held for the whole run. A semiclassical transform would recycle one | A | 4,096 of the 12,299 touched qubits | `main.prog` |
| Q2 | The modular multiplier holds four registers of `bits` qubits and three flags | A | 8,199 qubits | `modMulMCP.prog`: `q: 4*bits + 3` |
| Q3 | An idle qubit is free. On the machine it needs a decoder, gates, classical bandwidth and fresh ancillas every round | A; M for the size | limit 1 | the maintenance rule; machine file |
| Q4 | Our source declares a band of `m` record cells as data qubits | S | 4,092 untouched logical qubits, 5.96 M physical qubits | `main.prog`: `q: rec + m` |

### Success and error

| # | Assumption or gap | Class | Size | Evidence |
|---|---|---|---|---|
| E1 | The code distance can be chosen without looking at the algorithm's length | A | at least 75 expected failures per run at distance 27; distance 33 needed at the 370-day floor | the paper's law, `py:85-88` of its script |
| E2 | The program's specification gives one run the textbook bound, Pr ≥ 4e⁻² / (π² (log₂ N)⁴): about 3.1 × 10⁻¹⁵ at this N. The true probability of order finding is far higher; the sharper analysis is not formalized for this program. Gidney–Ekerå's program carries Ekerå–Håstad's bound, about 0.99 before noise at its certified point | S | proof strength, not a measured rate | `main.spec.prog`; `shor_correct` (`Semantic/Composition/RowClose.lean`) |
| E3 | Our printed noise term L = p_L·N_L + p_T·N_T + p_I·N_I counts seven T states per Toffoli (the lowering then uses one AutoCCZ state) and charges idle rounds to a schedule that does not exist yet | C | N_T over-counts by 7; N_I not known | `Vanilla.qppm` noise block |

### What our own system had to learn from this program

| # | Finding | State |
|---|---|---|
| U1 | The VM refused the listing form of the program: the interval of the argument `a^(2^(m-(j+1))) % N` needed 3^(2^4095), over its evaluation limit (`ARITHMETIC_LIMIT`). A remainder by N ≥ 1 is below N whatever the power is | rule and six cases on branch `vm-remainder-rule` (d2cfb877); accepted by the VM's owner, not installed yet |
| U2 | The carry-pipelining pass of the lowering accepted the controlled ripple chain, which it cannot overlap (limit 3), and produced a 26,179-line helper | the stage is lowered without that pass ([`d8ef886a`](../Vanilla.qec)); a repair of the pass's test is proposed by its lane |
| U3 | The timed compile of this small program holds 4.1 GB of live data before scheduling starts and an estimated 8 to 12 GB in all; on the shared machine it has to run alone | no listing yet |
| U4 | The uncontrolled gadgets of the source are lowered and scheduled although the program reaches only their controlled twins | costs compile memory, not run time |
| U5 | The controlled twins carry no printed contract in the logical-measurement stage (`ensures unspecified`); their meaning is proved in Lean on the source (`CtrlDescend.lean`), not read from the artifact | open |
| U6 | The front end compiled only sources named in its table | fixed: it takes a source by its path ([`f73eb170`](../../../../compiler/lib/prog_to_qppm/progc.ml)) |

## Status of each stage

| Stage | State |
|---|---|
| Source [`Vanilla.prog`](../Vanilla.prog) | the distance-27 surface code and a `use` of the proof-bound `Shor.prog`; 0 well-formedness errors |
| Logical measurements [`Vanilla.qppm`](../Vanilla.qppm) | generated (md5 `035ef997`); line-identical to its compile; differs from the stored `Shor.qppm` in the header's code and witness lines only |
| Code level [`Vanilla.qec`](../Vanilla.qec) | generated with twelve of the thirteen options of Gidney–Ekerå's stage (md5 `af3faef7`); every Toffoli is one AutoCCZ state; carried preconditions at the point: 101 hold, 0 fail, 6 not decidable by the tool |
| Timed listing | **not compiled yet** (U3). Command: [Reproduce](#reproduce) |
| Refusal on the title machine | **not run yet**; expected from limit 1 at the compiler's maintenance reservation |
| VM verdict | **none yet**; needs the listing and the rule of U1 |
| Logical counts | proved in Lean ([`Papers.lean`](Logical/SystemBounds/Papers.lean), build target `FormalRV.Targets.Vanilla`) |
| Timing theorem | none, as for the three papers |

## Reproduce

From the repository root, with the compiler built (`compiler/README.md`):

```
main.exe progc FormalRV/Audit/Vanilla/Vanilla.prog --check
prepare_qec.exe FormalRV/Audit/Vanilla/Vanilla.qppm --code surface --distance 27 --requires --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz -o OUT.qec
check_qec_requires.exe FormalRV/Audit/Vanilla/Vanilla.qec --inputs FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs
qec_sys_staged.exe FormalRV/Audit/Vanilla/Vanilla.qec --machine FormalRV/Audit/Vanilla/Resource/Inputs/register_tiles.machine -o OUT.sysprog --maintenance background --point FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs --report OUT.json --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts
```

The first three commands take seconds. The fourth is the timed compile with Gidney–Ekerå's 23 options; run
it with `FORMALRV_HEAP_BUDGET_MB` set and with the machine to itself. The same command with
`--machine FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine` is the expected
refusal. The Lean counts: `lake build FormalRV.Targets.Vanilla`.

## Supporting material

| Material | Scope |
|---|---|
| [Logical and system bounds](Logical/SystemBounds/README.md) | the Lean modules behind the counts |
| [System obligations](System/README.md) | the system-level proof boundary |
