# Vanilla Shor on the Gidney–Ekerå machine: resource findings

[Guide](../README.md) · [Inputs](Inputs/README.md) · [Semantic proofs](../Semantic/README.md) · [Gidney–Ekerå findings](../../GidneyEkera2021/Resource/README.md)

**The question.** Take the architecture of Gidney and Ekerå's 2021 estimate unchanged: the distance-27
surface code, lattice surgery, AutoCCZ factories, the same compiler passes and the same machine file.
Replace only the algorithm by textbook Shor: one controlled modular multiplication per exponent bit,
schoolbook modular addition by ripple carry, no windows, no lookups, no runways. What does the same
pipeline say?

**The answer.** Compiled with the recipe of the Gidney–Ekerå audit and one more option, which changes only
the form of two loops, one run
of textbook Shor takes **10.68 years** on a machine of 30 million qubits, against 13.37 days on 19 million:
292 times longer. It
needs about 580 times more Toffolis, does not fit on the paper's machine, and cannot finish at distance
27. Three of these findings do not depend on our scheduler: whatever the schedule, one run takes at least
77 days for its magic states alone, and at least 370 days in our surgery model because every gate hangs on
one control qubit; in those 77 days the paper's own error law already expects 75 logical failures. The
10.68 years and the 26.1 million qubits are the compiler's figures, and the independent VM validates the
listing at exactly those figures ([status](#status-of-each-stage)). That verdict took four repairs of our
own tools, each found on this program (findings U1 and U7 to U9), and the audit is also made
[gadget by gadget](#the-audit-gadget-by-gadget).

One run is not the whole cost. The stage of logical measurements bounds the success of one run by the
ideal circuit's success minus the approximation error of its rotations minus the logical error, and that
bound is what proves a number of shots. The ideal circuit succeeds with probability at least
4/(300 π²) = 1.35 × 10⁻³ at this modulus and the approximation error is at most 2.44 × 10⁻⁴, so a machine
without logical errors needs at most 904 shots. At distance 27 the idle qubits alone are expected to fail 5,153
times in one run, and the bound proves no number of shots at all
([error budget and shots](#the-error-budget-of-one-run-and-the-number-of-shots)).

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
| Compiled schedule, one run | 13.37 d | **3,900.8 d = 10.68 years** | 292 | the same 23 options; Vanilla also `distance-loops`, which changes the form of two loops and 0.065 s of the total. Vanilla: validated by the VM |
| Qubits in the program's contract | 15,657,397 of 19,248,768 | 26,061,827 of 30,064,832 | 1.66 | staged compiler |
| One modular addition, compiled | 2.243 s, its table lookup included | 20.08 s | 9.0 | staged compiler |
| Compiled time per Toffoli | 426 µs | 213 µs | 0.50 | the rows above |
| Factories held at once | 8 of 28 | 10 of 28 | | staged compiler |
| VM verdict | not walked for this compile | **RESOURCE_VALIDATED**: runtime and qubits equal to the compiler's, 10 factories, 18,535 decoders | | independent VM of `b4ad3f2b`, strict mode |

Gidney–Ekerå's counts and paper figures are those of [its findings](../../GidneyEkera2021/Resource/README.md).
Its compiled figures here are of its installed code-level stage compiled on 2026-10-12 with the compiler
that first compiled Vanilla (listing md5 `87bea500`; [status](#status-of-each-stage)); the audit's own record of 2026-10-08 is 13.62 days with an
earlier compiler. "Calculation" means arithmetic on proved counts, on the text of the code-level stage and
on the machine file. It is not an executed listing and not a VM verdict.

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

## Where the 10.68 years go

The figures are the contracts that the compiler derives for each gadget at the RSA-2048 point and prints
in the listing (`spec <gadget>`); the program's contract is 337,028,142,051,340,311 ns, and the VM's
bound is the same number.

| Level | Time | Share or count |
|---|---:|---|
| Program | 3,900.8 d | 100% |
| 4,096 controlled modular multiplications | 22.85 h each | 99.993% |
| Inverse Fourier transform | 6.18 h | 0.0066% |
| One controlled multiplication by a constant | 11.43 h | 2,049 controlled modular additions |
| One controlled modular addition | 20.08 s | 16,785,408 in the program |
| — its eight controlled ripple chains | 2.007 s each | 80.0% of the addition |
| — its six controlled loads of a constant | 0.669 s each | 20.0%, every bit charged as set |
| One controlled adder cell inside a chain | 980 µs | five Toffolis, 196 µs each |
| One controlled CNOT of a constant load | 327 µs | one Toffoli |

A cell requests its five AutoCCZ states together when it starts, and the chain overlaps that wait with the
previous cell, so the 135 µs factory latency is paid once per chain, not once per Toffoli. The 196 µs per
Toffoli are surgery and decoding: the three operand merges of a Toffoli start 51.4 µs apart, and the
fix-ups wait for their decodes. The control wire's floor is 116 µs per cell (limit 3 below); the compiled
cell is 8.4 times that. The schedule holds 10 of the 28 factories at once.

The compiled time per Toffoli is half of Gidney–Ekerå's (213 µs against 426 µs), because that program
spends most of its time in table lookups, which textbook Shor does not have. So the same compiler is not
harsher on the textbook program. The factor of 292 is the algorithm's: 583 times more Toffolis, each
compiled at half the cost.

The compiled run is 10.6 times the control-wire floor, 44 times the magic-state floor and 21 times the
paper's rate of one Toffoli per reaction time. For Gidney–Ekerå the compiled run is 64 times the paper's
own model.

## Three limits that no schedule removes

**1. The paper's machine cannot hold the register.** The compiler refuses the program on the title
machine: "`reserve-maintenance`: the background maintenance of the data blocks needs 16391 of decoders,
above the machine's 12276". The title machine has 12,276 tiles, with one decoder each. Keeping one idle logical qubit alive at distance 27 takes one decoder, 704 gates in flight,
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
logical qubit beyond Gidney–Ekerå's, 30,064,832 qubits. On it the compiler reserves 16,391 decoders,
11,539,264 gates in flight, 23,865,296 bits/µs and 47,730,592 ancilla qubits/µs for the idle register
before it schedules anything, and the program's contract is 26,061,827 qubits: 23,881,687 for the
register and its measure qubits, 2,180,140 for factories and surgery.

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
Gidney–Ekerå lookup addition takes 36 ms in the paper's model and 2.243 s compiled, table lookup included.

The paper's rate, one Toffoli per 10 µs reaction time, would give 183 days. Limit 3 shows that this rate is
not available to textbook Shor: reaction-limited addition needs the Toffolis of consecutive adder cells to
overlap, and a single control qubit forbids it. The textbook circuit assumes that a control can be used
everywhere at once; on a surface-code machine that takes a fan-out the circuit never builds.

**What the limits do to the error budget.** The paper's law charges 10⁻¹⁵ per logical qubit per cycle at
distance 27. Over the 12,299 touched qubits alone, at our round of 1,075 ns, it expects 75.9 logical
failures in 76.8 days, 87 in 88.3 days and 365 in 370 days, against 0.18 for the paper's own 5.05 hours.
By the same law the 370-day floor needs distance 33 for fewer than one expected failure (0.45; distance 31
gives 4.2), and a distance-33 tile has 2,312 qubits instead of 1,568.

Over the compiled 10.68 years the law expects 5,139 logical failures on the 16,391 maintained qubits
(3.1 × 10¹⁴ rounds), against 10.2 for Gidney–Ekerå's compiled 13.37 days on its 9,493. It needs distance 35 for fewer
than one (0.67; distance 33 gives 6.3), and a distance-35 run is longer again. So the algorithm decides
the code distance: a longer program needs a larger code, which is slower and larger again. An estimate
that prices time and success separately cannot show this.

## The error budget of one run, and the number of shots

A runtime and a qubit count describe one run. The run must also succeed, and the cost of factoring is the
cost of one run times the number of runs (shots). The logical-measurement stage states the success of one
run in one row ([`main.spec.qppm`](../Vanilla.qppm)):

```
Pr[the order is found]  ≥  4 / (π² · K(N))  −  E  −  (p_L·N_L + p_T·N_T + p_I·N_I)
```

`K(N)` is the largest k with k! ≤ N; the row prints it as a count,
`Σ k < ilog2(N) + 1 . (if (Π i < k + 1 . (i + 1)) ≤ N then 1 else 0)`. The first term is the success of
the ideal circuit. `E` is the approximation error: the sum of the synthesis errors of the rotations. The
last term is the logical error: `N_L` measurements and `|Y+⟩` preparations at rate `p_L`, `N_T` magic
states at rate `p_T`, `N_I` idle block-rounds at rate `p_I`
([design note](../../../../docs/design/LOGICAL_NOISE_LOCATIONS.md)). If the right side is a number p > 0,
then none of k runs returns the order with probability at most (1 − p)^k, and the expected number of
shots up to the first run that returns it is at most 1/p
(`FormalRV/Shor/OrderFinding/RepeatedRuns.lean`). Every value a run returns passes the classical check
a^d ≡ 1 and is therefore a multiple of the order, so the smallest value returned so far is the order as
soon as one run has succeeded.

**Where the first term comes from.** One run returns the order r when the measured phase is the closest
fraction to s/r for an s coprime to r. There are φ(r) such s and each has probability at least 4/(π² r),
so the ideal circuit succeeds with probability at least (4/π²)·φ(r)/r (`shor_sum_ge_totient`). The
order has ω distinct prime factors, each at least 2 and all different, so the largest is at least ω + 1
and their product is at least (ω + 1)!. That product divides r, and r < N, so (ω + 1)! ≤ N and
ω + 1 ≤ K(N). With φ(r)/r ≥ 1/(ω + 1) this gives φ(r)/r ≥ 1/K(N)
(`FormalRV/Shor/OrderFinding/TotientFactorialBound.lean`). Until 2026-10-13 the row carried the textbook
form 4e⁻²/(π² (log₂ N)⁴), which the same proof reached by weakening 1/(ω + 1) twice. At RSA-2048 that
form is 3.1 × 10⁻¹⁵, a factor of 7.8 × 10¹⁰ below the approximation error, so the row proved nothing.

At the [RSA-2048 point](Inputs/README.md):

| Term | Count at the point | Value | Evidence |
|---|---|---:|---|
| Ideal success of one run | K(N) = 300: 300! ≤ N < 2²⁰⁴⁸ ≤ 301! | at least 4/(300 π²) = 1.351 × 10⁻³ | Lean: the row of the source ([outcomes](../Semantic/Readout/Outcomes/README.md)), and `invFact N ≤ 300` below 2²⁰⁴⁸ |
| Approximation error `E` | 8,386,560 controlled rotations of the inverse Fourier transform, three synthesized rotations each. 4,095 are exact; 118,320 use a certified Clifford+T word, each within 8.1 × 10⁻¹¹ to 9.9 × 10⁻¹⁰; 8,264,145 are dropped (angle below π/2³³) | at most 2.44 × 10⁻⁴; exactly 2.4287 × 10⁻⁴ (words 2.25 × 10⁻⁴, dropped rotations 1.8 × 10⁻⁵) | Lean for the bound (`Logical/ErrorBudget/ApproxError.lean`: every row of the triangle is at most the full row, the 29 certified words summed exactly and a geometric tail); calculation on the same table for the exact value |
| Ideal success minus `E` | | more than 1.1069 × 10⁻³ | Lean (`Logical/ErrorBudget/Shots.lean`) |
| Idle, `p_I·N_I` | `N_I` ≤ 5,152,793,654,127,003,754 block-rounds of the validated listing | 5,153 at the paper's law, 10⁻¹⁵ per logical qubit per round at distance 27 (5,139 of it on the 16,391 register qubits) | count: the VM's location report ([verdict](Reports/RegisterTiles_q30M.vm.json), `block_rounds`); rate: the paper's fit |
| Measurements, `p_L·N_L` | 65,765,178,376,192 measurements in the row's count, and the `\|Y+⟩` preparations; the listing makes 46,092,963,747,555 merge read-outs | no rate in the paper | the row's `meas` column evaluated; the VM's count |
| Magic states, `p_T·N_T` | 11,075,559,020,697 T states at this stage, seven per Toffoli; the listing consumes 1,582,217,736,192 AutoCCZ states and 123,620,007 T states | not evaluated | the row's `magicT` column evaluated; the VM's counts. (11,075,559,020,697 − 34,867,353 T states of rotations) / 7 is exactly the VM's AutoCCZ count |

**The number of shots.**

1. *On a machine without logical errors: at most 904.* One run succeeds with probability more than
   1.1069 × 10⁻³, so the expected number of shots is at most 904 (`expected_shots_le_rsa2048`), and 6,241
   shots all fail with probability at most 10⁻³. At 10.68 years a shot, 904 shots are 9,650 years. This
   is what is proved, not what is expected: the true success of the ideal circuit is higher (see the end
   of this section).
2. *At the paper's distance, 27: none.* The idle term alone is 5,153 by the paper's own error law, so the
   right side of the row is negative and the row proves nothing about the run. The 10.68-year run is
   validated as a schedule; it is not expected to return the order once. For the row to keep half of
   its 1.107 × 10⁻³, the idle rate would have to be 1.1 × 10⁻²² per block-round, seven orders of
   magnitude below the paper's 10⁻¹⁵ at this distance.

So at Gidney and Ekerå's distance textbook Shor does not return the order: one shot runs for 10.68 years,
in which the paper's error law expects 5,153 logical failures. And one shot is not enough even on an
error-free machine: the textbook circuit succeeds only when the measured phase is a fraction in lowest
terms, for which 1 in 740 is proved.

What is proved and what is calculated: the first term is a Lean theorem about the source program for
every N, K(N) ≤ 300 below 2²⁰⁴⁸ is a Lean theorem, and so are the bound on `E` at 4,096 exponent qubits
and the step from one run to the number of shots. The three counts of the logical error are
calculations on the row and on the VM's verdict. That the compiled program under located noise
meets the row with `E` and the logical error is proved for the three papers' programs
(`artifact_meets_printed_spec`) and not yet instantiated for this one (finding E5). Two neighbouring
bounds, for scale: 1/(log₂ N + 1), which the proof passed through, gives 1.98 × 10⁻⁴ and is still below
`E`; the product of 1 − 1/p over the first 233 primes, the most that fit under N, would give 0.031 and
at most 33 shots, and is not proved here.

## What the textbook circuit assumes without saying

Classes: **A** the algorithm as textbooks state it; **M** a number or rule of our machine model; **S** our
source program; **C** our compiler or VM.

### Time

| # | Assumption or gap | Class | Size | Evidence |
|---|---|---|---|---|
| T1 | A control qubit can drive every gate of a multiplication at once. On the machine it is one patch that takes one merge at a time | A | at least 370 d (limit 3) | `!ctl!MAJ.qec`, `!ctl!UMA.qec`, `!ctl!MAJinv.qec`: 4 merges on `__cw`, 5 on the scratch `__anc`, 27 rounds each |
| T2 | "Controlled-U" is a primitive. A controlled CNOT is a Toffoli; a controlled Toffoli is three Toffolis and a scratch qubit | A | 5 Toffolis per adder cell instead of 1 | the control-elimination pass (`ctrl_elim.ml`); its Lean twin `CtrlDescend.lean` |
| T3 | Modular addition by add, compare, subtract and uncompute, each a full ripple pass and its inverse | A | 8 chains per addition, 87% of its Toffolis | `cAddModN.prog` and its four callees |
| T4 | The constants `a^(2^k) mod N` and their shifts are free: 16,785,408 numbers of 2,049 bits, computed classically, and their bits decide which gates exist | A; C for the charge | the listing charges every bit as set: at most 13% of the Toffolis (12,294 of 94,257 per addition) and 20% of the compiled time (4.02 of 20.08 s), about half of that on average | `prepMasked.prog`; limits and counts above |
| T5 | A Toffoli has unit cost: its magic state arrives when wanted | A; M for the size | 76.8 to 88.3 d on 28 factories (limit 2) | `paper_title.machine`: 28 factories, 135,000 ns |
| T6 | The inverse Fourier transform is coherent: 8,386,560 controlled rotations. Our lowering synthesizes those of depth at most 32 and leaves the deeper ones empty | S | 6.18 h compiled | `qftInv.prog`; `prepare_qec`: "depths 1-32; deeper requests are empty" |
| T7 | Route latency (100 ns), decoder bandwidth (728 bits/µs), frame-update time (40 ns), the split of the 1 µs cycle (a round is 1,075 ns) | M | as in the Gidney–Ekerå study | `paper_title.machine` |
| T8 | The three operand merges of a Toffoli run one after the other, 51.4 µs apart, and its fix-ups wait for decodes: 196 µs per Toffoli where the control wire alone asks for 29 µs | C; M for the decode times | 8.4 times the control-wire floor of a cell | `spec !ctl!MAJ` of the listing: 1,114,880 ns alone, 980 µs in a chain |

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
| E2 | The textbook bound on one run, Pr ≥ 4e⁻² / (π² (log₂ N)⁴), is about 3.1 × 10⁻¹⁵ at this N: it comes from weakening φ(r)/r ≥ 1/(ω + 1) twice. The true probability of order finding is higher still than the bound now in the row; a sharper analysis (the product over the primes) is not formalized. Gidney–Ekerå's program carries Ekerå–Håstad's bound, about 0.99 before noise at its certified point | A; S for the bound | fixed on 2026-10-13: the row carries 4/(π² K(N)), K(N) the largest k with k! ≤ N, 1.35 × 10⁻³ at this N | `main.spec.prog`; `Shor/OrderFinding/TotientFactorialBound.lean`; `vanillaShor_outcomes_via_chain` (`Semantic/Readout/Outcomes/ChainOutcomes.lean`) |
| E3 | Our printed noise term L = p_L·N_L + p_T·N_T + p_I·N_I counts seven T states per Toffoli (the lowering then uses one AutoCCZ state). Its idle count is the schedule's: the validated listing gives 5.15 × 10¹⁸ block-rounds | C | N_T over-counts by 7 | `Vanilla.qppm` noise block; the VM's location report |
| E4 | Rotations are free and exact. The certified Clifford+T words and the dropped small rotations of the inverse Fourier transform cost up to 2.44 × 10⁻⁴ of success probability: 7.8 × 10¹⁰ times the textbook bound of E2, 18% of the bound now in the row | A | 904 shots instead of 740 before logical error ([budget](#the-error-budget-of-one-run-and-the-number-of-shots)) | the row of `main.spec.qppm`; `ctDepthEps` |
| E5 | The row with `E` and the logical error is printed by the compiler. For the three papers it is proved for the compiled artifact (`artifact_meets_printed_spec`); for this program that theorem is not instantiated | C | proof coverage | no `Semantic/Compilation` here |

### What our own system had to learn from this program

| # | Finding | State |
|---|---|---|
| U1 | The VM refused the program's classical constants: `a^(2^(m-(j+1))) % N` needs 3^(2^4095), over its evaluation limit (`ARITHMETIC_LIMIT`). It evaluates such an argument in two places. As an interval: a remainder by N ≥ 1 is below N whatever the power is. As a number, once the VM has cut the loop to single trips: the value is a modular exponentiation | fixed, both gated by the VM's owner (suite, 2,800 example pairs and 5,436 random listings without a verdict difference): the interval rule in `d777bfea`, the exact rule in `669af745` and `0a4dda0a` with thirteen cases in all. The exact rule changes one pinned verdict of the VM's suite, by the owner's agreement: `(2^2000000) % 2` was a refusal and is 0 |
| U7 | With both rules the VM cannot finish this listing in practice. A controlled modular addition begins by asking whether its constant is 0 (`case 1 - (1 - cst)`). The VM gives the constant an interval, but it takes a `case` selector by its interval only when the selector reads a bounded input table; here it refuses ("symbolic truncated subtraction changes sign over the region", "abstract-fallback `!ctl!cAddModN`") and cuts the loop over the multiplier's bits to single trips. A diagnostic run of the VM of `0a4dda0a` then walked 227 additions in 241 CPU-seconds, each with its own constants, and passed 6 GB of memory after five minutes. The program has 16,785,408 additions: about 200 CPU-days at that rate. A 17-line listing reproduces it; the same listing without the `case`, or with the constant passed on as `2^bits - cst`, is summarised in one walk | fixed in `b4ad3f2b` by the VM's owner (the bounded `case` for an abstract classical argument): the constant keeps its interval through the `case`, both arms are charged, and the VM walks the controlled addition twice instead of 16.8 million times. It charges every bit of every constant as set, as the compiler does; the project owner decided on 2026-10-12 that this upper bound is the figure wanted for textbook Shor. Gate: 6 pieces of Gidney 2025's listing and 8 of Gidney–Ekerå's equal in every verdict field with the rule taken 0 times; here it is taken twice |
| U8 | The VM cut a statement's time from its instruction at the first word spelt like a unit (`ns`, `us`, `µs`, `ms`, `s`). The inner loop of the inverse Fourier transform has the index `s`, and its rotations start at `@(Σ … synthLennZ[i - s + 2] …) ns`: the VM took the index for the unit seconds and refused the statement (`EXPRESSION: incomplete expression`, line 44039). Gidney–Ekerå's 416 statements of the same form pass only because their index has another name. Found by the first walk to get past the modular exponentiation, a trial run of the VM with the candidate rule of U7 | fixed in `bb3be521` by the VM's owner, with our independent reading: the unit is the first unit word after a complete expression. At most one cut gives one, because the expression grammar has no juxtaposition, so no statement is read two ways. Three cases; 2,800 example pairs and 5,436 random listings without a verdict difference. The Python readers have the same cut and are to be retired, not repaired |
| U9 | The inverse Fourier transform is a triangular double loop, `for i < n: for s < i:` with three rotations of distance `i - s + 2`: 8,386,560 pairs at n = 4,096. A rotation's length, its time and its ancilla offsets are table values read at the distance, which changes on every inner trip. The VM therefore cuts the outer loop to single trips and halves the inner loop down to single pairs, and reuses no walk of a rotation. Trial runs (the VM of `bb3be521` with the candidate rule of U7, which plays no part in this gadget): the gadget cut out of the listing with the 16 gadgets it reaches validates at n = 6, 12 and 20 in 5, 10 and 21 CPU-seconds and passes 1.5 GB of memory at n = 28; on the full listing the walk went from under 2 GB to its 6 GB cap within about three minutes of entering the loop. In the listing's own tables only distances up to 32 have a non-empty rotation: 122,415 pairs do something and 8,264,145 are calls of length zero. The Cain–Xu listing showed the same on the same day (about 13 hours for its transform, [design note](../../../../docs/design/VM_COMPILER_PERFORMANCE.md)) | fixed by the listing's form: the staged option `distance-loops` (`2cc8093b`) cuts the nest at the last distance that has a word, 30, and counts the last 30 wires by distance, in the source's order. The first 30 outer trips stay as they were (435 pairs); the other 4,066 are one range. The 8,264,145 empty rotations stay in the listing as calls of an empty walk at the table's first empty index (the compiler's demand check counts one walk per rotation and refuses to drop them). The VM of `3d480de4` then validates the transform alone in 64 cpu-s. Cost: the transform's derived `qubits` contract is looser (3,623,380 to 4,057,754; the program's is unchanged), and two of the compiler's own checks prove less of this gadget (4 allocation separations not proved, 516 more overlapping loops unverified); exclusive use at the point is the VM's own check |
| U10 | The repository's installer of machine points (`scripts/point_folder.py`) reads the md5 of machine, point and listing from a block `md5` of the compile report; the compiler has written them as `machine_md5`, `point_md5`, `listing_md5` since before the installer existed. No paper has installed a point folder yet, so nobody met it | open: the listing is installed as the stage folder [`Vanilla.sysprog`](../Vanilla.sysprog) by the shared writer, and the verdict and report as files under `Reports/`; the installer's consistency checks (levels 1 and 2 of `docs/design/PROGRAM_STAGE_FOLDERS.md`) do not run on them |
| U2 | The carry-pipelining pass of the lowering accepted the controlled ripple chain, which it cannot overlap (limit 3), and produced a 26,179-line helper | the stage is lowered without that pass ([`d8ef886a`](../Vanilla.qec)); a repair of the pass's test is proposed by its lane |
| U3 | The timed compile of this small program holds 5.3 to 5.9 GB of live data, 7.1 GB inside the controlled twins (five AutoCCZ Toffolis in one gadget); on the shared machine it has to run alone | compiles in 8 min 42 s with `FORMALRV_HEAP_BUDGET_MB=8000`; the cause is with the compiler's lane |
| U4 | The uncontrolled gadgets of the source are lowered and scheduled although the program reaches only their controlled twins | costs compile memory, not run time |
| U5 | The controlled twins carry no printed contract in the logical-measurement stage (`ensures unspecified`); their meaning is proved in Lean on the source (`CtrlDescend.lean`), not read from the artifact | open |
| U6 | The front end compiled only sources named in its table | fixed: it takes a source by its path ([`f73eb170`](../../../../compiler/lib/prog_to_qppm/progc.ml)) |

## The audit, gadget by gadget

The whole listing is walked by the VM once, for the verdict below. Before that each of the 40 gadgets the
program reaches was cut out of the listing with the gadgets it calls, under a program that calls it once
(at the last trip of the loops on its path from the program), and walked alone, in strict mode at the
RSA-2048 point. A rung needs at most 2.5 GB and four minutes, so a problem shows in the gadget that has it:
all four repairs U1 and U7 to U9 would have been found this way without one whole-program run, and the last
one was.

| Rung | Gadgets | Verdict alone | VM time | Peak memory |
|---|---|---|---:|---:|
| Round and item gadgets | `surfaceRound`, the 5 one-wire and 5 two-wire rotation items | validated at the contract's runtime | under 5 s each | 0.2 GB |
| Cells and small gadgets | `!ctl!MAJ`, `!ctl!MAJinv`, `!ctl!UMA`, `!ctl!prepConst`, `!ctl!prepMasked`, `!ctl!qubitSwap`, `nparH`, `measurePhase`, `swapW` | validated at the contract's runtime | under 4 s each | 0.2 GB |
| Rotation walks | `synthRotnZ`, `synthRotpZZ` | validated at one depth (a walk's contract is its longest word) | 4 s each | 0.2 GB |
| Chains over 2,049 bits | `!ctl!majChain`, `!ctl!majChainInv`, `!ctl!umaChainRev`, `!ctl!revRegSwap`, `!ctl!swapAccMult`, `!ctl!encodeAdapter` | validated at the contract's runtime | 15 to 52 s | 0.4 to 1.3 GB |
| Adder and comparisons | `!ctl!adder`, `!ctl!compareConst`, `!ctl!ctrlCompare`, `!ctl!condAdd`, `!ctl!condSub` | validated at the contract's runtime | 73 to 91 s | 1.6 to 1.7 GB |
| Controlled modular addition | `!ctl!cAddModN` | validated: 20,076,341,642 ns | 166 s | 1.8 GB |
| Modular multiplications | `!ctl!modMulConst`, `!ctl!modMulInPlace`, `!ctl!modMulMCP` | validated at the contract's runtime; these three need the rule of U7 | 164 to 201 s | 1.7 to 1.8 GB |
| Inverse Fourier transform | `qftInv` | validated: 22,245,587,266,805 ns; needs the listing form of U9 | 83 s | 2.5 GB |
| Helpers on a caller's block | `encodeYPlus`, `surfaceRoundLogicalAncilla` | cannot stand alone (the VM rightly refuses a block nobody requested); walked inside every rung above them | | |

38 gadgets are validated alone, 36 of them at exactly the runtime of their compiled contract. The rungs up
to the controlled modular addition and the transform were walked by the VM of `3d480de4`, the three
multiplications by the VM of `b4ad3f2b`. The cutter copies blocks of the listing and rewrites the
arguments of one call; it evaluates nothing and judges nothing. A rung is evidence about one instance of a
gadget; the statement about every instance and about the machine's capacity is the whole walk's.

## Status of each stage

| Stage | State |
|---|---|
| Source [`Vanilla.prog`](../Vanilla.prog) | the distance-27 surface code and a `use` of the proof-bound `Shor.prog`; 0 well-formedness errors |
| Logical measurements [`Vanilla.qppm`](../Vanilla.qppm) | generated (md5 `035ef997`); line-identical to its compile; differs from the stored `Shor.qppm` in the header's code and witness lines only |
| Code level [`Vanilla.qec`](../Vanilla.qec) | generated with twelve of the thirteen options of Gidney–Ekerå's stage (md5 `af3faef7`); every Toffoli is one AutoCCZ state; carried preconditions at the point: 101 hold, 0 fail, 6 not decidable by the tool |
| Timed listing [`Vanilla.sysprog`](../Vanilla.sysprog) | compiled on `register_tiles.machine` at the RSA-2048 point by the compiler of `2cc8093b` with the 23 options of Gidney–Ekerå's recipe and `distance-loops`: 8,494,818 bytes, md5 `55aa870c`; program contract 337,028,142,051,340,311 ns and 26,061,827 qubits; 40 gadget contracts derived, 21 gadgets unreached. Without `distance-loops` the same compiler gives the listing of the first compile, byte for byte (md5 `0ceaac1f`; 337,028,142,116,281,386 ns): the option moves one contract of 40, the transform's. The compiler's own checks: every emitted template matches the code (0 unverified); 3,389 allocation separations proved, 4 not proved (all in `qftInv`, U9); 11,985 record-before-decode orders proved, 0 open; 338,416 conflicting trip pairs proved in order, 0 not proved, 11 loops not compared and 1,090 overlapping loops left unverified (574 without the option; Gidney–Ekerå's listing: 2,224) |
| Refusal on the title machine | run: the compiler refuses at its maintenance reservation after 71 s (16,391 decoders needed, 12,276 present); same code-level stage, point and options, machine md5 `74ad0daf` |
| Gidney–Ekerå baseline | its installed code-level stage (md5 `efbc1648`) compiled on 2026-10-12 by the compiler of `31214434` on its title machine, with the 23 options (that compiler first compiled Vanilla; the compiler of `2cc8093b` without `distance-loops` gives Vanilla's first listing byte for byte, and Gidney–Ekerå's stage was not compiled again with it): 1,155,481,336,741,085 ns = 13.37 d, 15,657,397 qubits, listing md5 `87bea500` |
| VM verdict | **RESOURCE_VALIDATED** by the VM of `b4ad3f2b` in default mode with `--require-specs` on the machine and point above: runtime_upper_bound_ns 337,028,142,051,340,311 and peak_qubits_upper_bound 26,061,827, both the compiler's; 10 factories and 18,535 decoders reserved; 40 gadget contracts checked, 21 gadgets unreached; 273 cpu-s, 2.4 GB. History of the walk: `ERROR ARITHMETIC_LIMIT` after 12 s on the VM of `d777bfea` (U1); a memory cap in the first of the 4,096 multiplications on the VM of `0a4dda0a` (U7); `EXPRESSION` at the transform's first statement (U8); a memory cap in the transform's double loop (U9) |
| Compile report and verdict | [`Reports/RegisterTiles_q30M.vm.json`](Reports/RegisterTiles_q30M.vm.json) is the VM's own JSON (local paths removed), [`Reports/RegisterTiles_q30M.compile.report.json`](Reports/RegisterTiles_q30M.compile.report.json) and [`Reports/GE2021_title_same_compiler.compile.report.json`](Reports/GE2021_title_same_compiler.compile.report.json): the compiler's own JSON, with the md5 of every input and of the listing, and every derived contract |
| Logical counts | proved in Lean ([`Papers.lean`](Logical/SystemBounds/Papers.lean), build target `FormalRV.Targets.Vanilla`) |
| Timing theorem | none, as for the three papers |

## Reproduce

From the repository root, with the compiler built (`compiler/README.md`):

```
main.exe progc FormalRV/Audit/Vanilla/Vanilla.prog --check
prepare_qec.exe FormalRV/Audit/Vanilla/Vanilla.qppm --code surface --distance 27 --requires --opt synth-rotations --opt grid-layers --opt fuse-cx --opt fuse-cz --opt fuse-fanout --opt fuse-ccz --opt fuse-toffoli --opt dead-port-read --opt fuse-cx-pair --opt reset-read --opt fuse-hcxh --opt autoccz -o OUT.qec
check_qec_requires.exe FormalRV/Audit/Vanilla/Vanilla.qec --inputs FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs
qec_sys_staged.exe FormalRV/Audit/Vanilla/Vanilla.qec --machine FormalRV/Audit/Vanilla/Resource/Inputs/register_tiles.machine -o OUT.sysprog --maintenance background --point FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs --report OUT.json --opt pack-calls,unroll-small,pipeline-loops,colour-rounds,parallel-decode,cat-checks,route-rounds,trip-clocks,round-major,peel-first,actual-services,layered-rounds,pack-loops,late-items,adaptive-pitch,independent-trips,presence-split,dyadic-clocks,min-arms,reserve-maintenance,derive-decoders,local-rounds,derive-contracts,distance-loops
resource_vm.exe FormalRV/Audit/Vanilla/Vanilla.sysprog --json --validate-resources --require-specs --machine FormalRV/Audit/Vanilla/Resource/Inputs/register_tiles.machine --inputs FormalRV/Audit/Vanilla/Resource/Inputs/rsa2048.inputs
```

The first three commands take seconds. The fourth is the timed compile with Gidney–Ekerå's 23 options
and `distance-loops`: 9 min 54 s and 8.4 GB of memory with `FORMALRV_HEAP_BUDGET_MB=8000`; it reproduces
the listing md5 `55aa870c` with the compiler of `2cc8093b`, and again byte for byte, with a compile report
equal in all 480 fields, with the compiler of `da7d0124` on 2026-10-13 (after the changes to the
pipeliner's port windows and to `reset-read`; the first two commands also regenerate their stages byte for
byte there). The fifth is the VM's walk: 4 min 33 s of CPU and 2.4 GB with `OCAMLRUNPARAM=s=8M,o=60`. The
VM of `c905a894` gives the same verdict in status, runtime, qubits, findings and every measured figure of
the 40 contracts; its work counters and the instance counts of six gadgets differ (the VM lane's run of
2026-10-13; the verdict file of record is the one of `b4ad3f2b`). The same command with
`--machine FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/paper_title.machine` is the refusal.
The baseline is the same command on `FormalRV/Audit/GidneyEkera2021/GE2021.qec` with that machine and
`--point FormalRV/Audit/GidneyEkera2021/Resource/Inputs/RuntimeGap/execution.inputs`. The Lean counts:
`lake build FormalRV.Targets.Vanilla`.

## Supporting material

| Material | Scope |
|---|---|
| [Logical and system bounds](Logical/SystemBounds/README.md) | the Lean modules behind the counts |
| [Error budget and shots](Logical/ErrorBudget/README.md) | the Lean statements behind the number of shots |
| [System obligations](System/README.md) | the system-level proof boundary |
