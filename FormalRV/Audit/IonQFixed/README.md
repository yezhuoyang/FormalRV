# IonQFixed: IonQ's program with a binary GCD exact on every input

**The IonQ audit proves the paper's failure rate except one premise: how many inputs the binary GCD's
record fails on. IonQFixed runs the same program at another of its parameter points, where that number
is zero, proves it, and counts what it costs.** The paper bounds the failures of its in-place
multiplications by a Monte Carlo estimate (21 failures in 10⁶ samples). The record's registers shrink
at the average rate of the binary GCD and its comparisons read the top 77 bits. No known argument
bounds how often such a record overruns its registers on uniform inputs. The failures are real and not rare among
structured inputs (1,989 of `u = 1 … 2000`). At IonQFixed's point the record compares whole registers,
keeps them as wide as its worst case and runs `2n + 1` steps. Lean proves that the record of every input
is exact (`RB = 0`), so the failure rate is proved with nothing assumed of the GCD.

[IonQ audit](../IonQ/README.md) · [Semantic proofs](Semantic/README.md) · [Resources](Resource/README.md) · [All audits](../README.md)

## The result

| | IonQ audit, the paper's point | IonQFixed |
|---|---|---|
| Program | [`IonQ.prog`](../IonQ/IonQ.prog/sources), stage [`IonQ.qppm`](../IonQ/IonQ.qppm/sources) | the same files; only the parameter point differs |
| Comparison width `gTr` | 77 (top bits) | 258 (the whole register) |
| Register padding `gPad` | 37: `min(258, 295 − ⌊1000k/1413⌋)` bits at step `k` | 181: at least `min(258, 514 − k)`, the record's worst case |
| Steps `3·gG` | 402 | 513 |
| Room for the stored flags `gM` | 346 | 504 |
| Zero/`p` swap in the replays `gFix` | first 37 steps | first 256 steps |
| Inputs whose record fails (`RB`) | premise: at most the paper's `0.000149304` of them | **0, proved** |
| Failure rate `p_f` of the windows | `≤ 0.03353` given the premise | **`≤ 1.08·10⁻⁴`, proved** |
| Mean success before faults | `≥ 0.55275` given the premise | **`≥ 0.65665`** |
| Mean success with faults of budget `Λ` | `≥ 0.4065` at the paper's `Λ ≤ 0.30731` | `≥ 0.65665·exp(−Λ)`; `Λ` is open |
| Toffolis, record / one replay | 150,306 / 272,252 | 328,583 / 354,222 |
| **Toffolis of a point addition** (without lookups) | 1,207,292 | **2,084,340 (+72.6 %)** |
| Toffolis of the program | 40,488,735 | 65,046,079 (+60.7 %) |
| **Logical qubits** | 1,506 | **1,822 (+21.0 %)** |
| Runtime, physical qubits | no listing | no listing |

The program's Toffolis are 28 point additions, each with its three lookups of `2^16 − 1` and its phase
lookup of `2^15 − 1`, and the first lookup of `2^18 − 1`.

The budget `Λ` is not the paper's at this point: the program is 61 % longer and 21 % wider. At the
paper's own `0.30731` the bound would read `0.4829`. That figure is for comparison only (`Semantic/
Compilation/MeanSuccess.fixed_at_paper_budget`). No listing of the program on the paper's device exists
at either point ([IonQ audit](../IonQ/README.md), "Not represented").

## Why the record is exact at this point

A step of the record takes two odd registers `u ≤ w`. It replaces `w` by `(w + u)/2` or `(w − u)/2`,
whichever is odd, and after a subtraction it swaps the two when `w` fell below `u`. With exact
comparisons the product `u·(w − u)` at least halves at each step. It starts below `p·2x < 2^(2n+1)`, and
while `w > u` it is at least 2, so `w = u` by step `2n` and the coprime pair is `(1, 1)`. The same bound
gives the widths: before step `k`, `u + w < 2^min(n+2, 2n+2−k)`, so neither register overflows and no
addition wraps. Until the first subtraction `u = p`. After it `u < p` and `w ≤ p`, and `w = p` happens
only right after that subtraction, before step `n + 1`. So no pair of registers is zero modulo `p`, and
their sum never is. `w` is zero modulo `p` under a subtraction only within the replays' first `n`
steps, where the zero/`p` swap acts. These are the conditions of the replays' count
(`IonQ/Semantic/Failure/GcdCount.RecGen`). The paper's point meets none of the four conditions (whole
comparisons, the widths, `2n` steps, the swap on `n` steps). A padding of 181 bits is the least that
meets the widths' bound at `n = 256`.

## What is verified, and what is assumed

| Claim | Evidence |
|---|---|
| At such parameters the record of every input `u ≠ 0` is exact and generic, `RB = 0` | `IonQ/Semantic/Failure/GcdWorst.rb_worst` |
| The point meets those parameters; its facts the arithmetic reads hold | [`Semantic/Failure/Point`](Semantic/Failure/Point.lean) `worstPar_fixed`, `rb_fixed`, `iqPoint_fixed` (decided) |
| The windows' failure rate over the paper's masks is at most `1.08·10⁻⁴` | `Point.pf_fixed` (evaluated `1.0757·10⁻⁴`: the replays' 512 steps at `2^−30` each, two GCDs a point addition, 28 point additions, and `7.6·10⁻⁷` from every other operation) |
| The artifact's mean success over the masks is at least `val` with `val·e ≤ 0.65665`, `exp Λ ≤ e` | [`Semantic/Compilation/MeanSuccess`](Semantic/Compilation/MeanSuccess.lean) `ionq_fixed_mean_success_at_point` |
| The point addition at this point is the sum on `secp256k1`, the record and the replays exact on sampled inputs, the top `requires` holds (48 clauses) | `ionq_source_cases.exe --fixed` (finite regression, [Validation](Resource/Reports/Validation.md)) |
| The Toffoli and qubit counts | the same run's counters |

Assumed, as at the paper's point: the fault budget `Λ`, the curve's facts (the prime field, a generator
of order `ordR`, the tables holding its masked multiples), the point's `requires` and fuel in the Lean
row context (checked in OCaml, not decided in Lean).

## Reproduce

```sh
dune build --root compiler ./analysis/ionq_source/ionq_source_cases.exe
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --fixed                 # counts, structured inputs, requires (about 70 s)
compiler/_build/default/analysis/ionq_source/ionq_source_cases.exe --fixed-fraction 100000  # the Lean predicates, sampled (about 6 min)
lake build FormalRV.Targets.IonQFixed
```
