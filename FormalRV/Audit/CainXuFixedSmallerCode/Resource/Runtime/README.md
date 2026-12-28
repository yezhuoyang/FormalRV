# CainXuFixedSmallerCode: layer runtimes and the success of a run

[Guide](../../README.md) · [Resource findings](../README.md) · [The whole program with windows](../Surgery/README.md#the-whole-program-with-windows) ·
[The Lean statement](../../Semantic/README.md) · [The baseline's rows](../../../CainXu2026/Resource/Runtime/README.md)

The program and its logical stage are CainXu2026's (`artifact_eq`), so the two upper layer rows are the
baseline's, computed again here on this study's files. What is this study's own is the run that the bound is
charged over, the listing with windows on the `[[468, 36, 20]]` code, and the rate of that code's block.

## Layer runtimes

`CainXuFixedSmallerCode.prog.runtime`, `.qppm.runtime` and `.qec.runtime` name the study's stages, the
baseline's inputs (`CainXu2026/Resource/System/Full/CainXu2026.paper_point.inputs`) and the baseline's price
lists (`CainXu2026/Resource/Runtime/CainXu2026.<stage>.services`). What a bound means and how a row is checked:
[the baseline's note](../../../CainXu2026/Resource/Runtime/README.md).

| Stage | Bound (ns) | Days | Report |
|---|---:|---:|---|
| `.prog` | 1,884,588,680,000,000 | 21.812 | `CainXuFixedSmallerCode.prog.json` (11,078,678,128 Toffolis) |
| `.qppm` | 48,217,729,910,000,000 | 558.08 | `CainXuFixedSmallerCode.qppm.json` |
| `.qec` | not established | | no report. The planner of 17 November passed 13 GB on this stage's plan and was stopped. The bound written in `CainXuFixedSmallerCode.qec.runtime`, 3,795,181,144,287,000,000 ns, is the baseline's row for its own code and is not checked for this stage. The file is there because the record below reads the register's blocks and the cycle through it |
| System, the run with windows | 50,528,818,244,291,000 | 584.82 | the compiler's schedule of the listing `c57cf3fe` ([Surgery](../Surgery/README.md#the-whole-program-with-windows)). The VM validates seven of the eight statements and the step the exponentiation repeats; the exponentiation as a whole has no verdict ([the verdict](../Surgery/README.md#the-vms-verdict)) |

The two reports were made on 2026-11-17 at `07633164d` (binary md5 `3f51a532`, `OCAMLRUNPARAM=o=40`), after the
planner fix of that day (`2b847179d`: a stage's cut into units no longer drops dependencies). Both rows are what
the baseline's reports of 2026-11-10 state.

## Success probability, row by row

The bound is proved at the `.qppm` layer, for the baseline and so for this study
([`StochasticSuccess.lean`](../../Semantic/Compilation/StochasticSuccess.lean), `success_at_windows`): a run
recovers with probability at least `exp(−Λ) · b`, `b = 0.9897` the fault-free bound and `Λ` the sum of
`q/(1 − q)` over the `.qppm`'s fault locations. The layers below are assumed to realise the rates. They supply
only the time of a run, which fixes the idle locations: every block of the register, one location per cycle of
1 ms. The table is `export_hierarchy.exe --expected-attempts`, stored as
[`CainXuFixedSmallerCode.expected_attempts.json`](../Reports/HierarchicalRuntime/CainXuFixedSmallerCode.expected_attempts.json).

| Row | Λ | Success bound | Expected runs, at most | Gap | Expected time |
|---|---:|---:|---:|---:|---:|
| Proved source success |  | 0.99 | 1.01 |  |  |
| + synthesis (approximation) error |  | 0.9897 | 1.01 | ×1.00 |  |
| + the `.qppm`'s logical measurements and states | 497.14 | 1.23·10^-216 | 8.13·10^215 | ×10^216 |  |
| + idle over the full program's longest path, 21.81 days | 506.75 | 8.27·10^-221 | 1.21·10^220 | ×14,860 | 7.22·10^218 yr |
| + idle over the PPM program's longest path, 558.08 days | 27,881 | 3.0·10^-12,109 | 3.33·10^12,108 | ×10^11,888 | 5.08·10^12,108 yr |
| + idle over the QEC program's longest path | | not established | | | |
| **+ idle over the run with windows, 584.8 days** | **754.70** | **1.70·10^-328** | **5.87·10^327** | ×10^112 over the row of the measurements and states | 9.40·10^327 yr |

So a run of the listing with windows succeeds with probability at least `exp(−754.71) · 0.9897`, about
10^-328. The bound is proved and it guarantees nothing: it is a lower bound, and nothing here says that a run
fails. No useful statement about the success of a run on this code is established.

The budget of the run with windows, term by term (`sc_budget`: at most 754.71, `sc_budget_ge`: at least 754.70):

| Locations | Count | Rate | Budget |
|---|---:|---:|---:|
| Logical measurements and `\|Y+>` preparations | 10,019,993,748,560 | 4.438·10⁻¹¹, one surgery of 14 cycles | 444.69 |
| Idle cycles of the register's 1,608 blocks | 81,250,339,736,820 | 3.17·10⁻¹² | 257.56 |
| `\|T>` states | 25,606,545 | 2·10⁻⁶ | 51.21 |
| CCZ states, one per Toffoli | 11,078,678,128 | 1.12·10⁻¹⁰ | 1.24 |
| **Λ** | | | **754.70** |

## The rate of the block

No error rate of the `[[468, 36, 20]]` code is published, and none is simulated here. The rate is
**extrapolated**. Cain et al. fit the block error per cycle of their own lifted-product code of distance 20,
`[[1122, 148, ≤ 20]]`, by `10^18.5 · p^10` (`main.tex` l.403). At `p = 10⁻³` that is `10^-11.5`, charged as
`3.17·10⁻¹²` per block and cycle (`rate_block_law`: at most 0.3% above the fit). It is the rate of a block of
that distance and is not scaled down for a block of 36 logical qubits where the fitted one has 148. A logical
measurement is one code surgery, 14 cycles at that rate, as the baseline charges its own. The rates of the
states, the source success and the synthesis error are the baseline's.

What the conclusion does and does not depend on:

- **The states alone give 52.45** (`states_budget_ge`: at least 52.4), at the paper's rates and whatever the
  code. The bound stays below `exp(−52.4)`, about 10^-23, at any block rate. The synthesized `|T>` states are
  51.2 of it.
- **Scaled by the block's size** (36/148 of the fit, 7.7·10⁻¹³) the block's terms are 170.8 and the budget
  223.3: a bound of about 10^-97.
- **For the block's terms to sum to 1** the rate must be 4.5·10⁻¹⁵ per block and cycle, 702 times below the
  extrapolated one. By the same fit that is `p = 5.2·10⁻⁴`.
- **The cycle.** Idle is charged at the paper's cycle of 1 ms. At the listing's own round of 891 µs the idle
  term is 289.1.
- **What is not charged.** A window is charged as its products' measurements, each 14 cycles of one block. The
  ancilla systems of the 35,088 windows, 1.3 to 3.2 times a block, are unthickened and have no rate of their
  own. The idle term charges the register's blocks only, not the blocks that hold fix-up ancillas and magic
  states.
- **The PPM row is not a run.** The PPM program's 558.08 days are the longest path of a stage in which every
  fresh qubit lives from its creation to its measurement at the prices of the PPM services. The row charges
  those lifetimes, 3.08·10^17 qubit-cycles at one 36th of the block's rate, 27,138 of its 27,881. The register's
  blocks over the 558.08 days are 245.8. The run with windows is charged its register's blocks, and what its
  ancillas do is in the measurements.
- **The serial reference** of the same lowering without windows, 6,482,821,925,553,320,000 ns (205.4 years):
  Λ = 33,542, a bound of 5.1·10^-14,568. The windows shorten the run by a factor 128 and the idle term with it.
- **The baseline of record**, the serial LP24 listing on the audits' standard machine, 4,474 years: Λ = 57,925,
  a bound of about 10^-25,157 ([the baseline's rows](../../../CainXu2026/Resource/Runtime/README.md#success-probability-row-by-row)).

## What rests on what

| Statement | Evidence |
|---|---|
| `Pr[a run recovers] ≥ exp(−Λ) · 0.9897` for every realisation of the artifact with budget at most `Λ` | Lean: the baseline's `success_probability_with_faults` through `artifact_eq` (`success_at_windows`) |
| The budget of the listed counts at the listed rates is in `[754.70, 754.71]` | Lean: `sc_budget`, `sc_budget_ge` |
| The counts are the `.qppm`'s, and the register has 1,608 blocks | OCaml: `compiler/analysis/system_sensitivity/shot_count.ml` (tests `shot_count_cases`) |
| A run takes 50,528,818,244,291,000 ns | the compiler's schedule; VM verdicts on seven of eight statements, none on the exponentiation |
| The block fails at 3.17·10⁻¹² per cycle | an input, extrapolated from another code of the same distance; not simulated |

## Reproduce

From the repository root (OCaml 5.3 on PATH):

```text
lake build FormalRV.Targets.CainXuFixedSmallerCode
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
dune test --root compiler analysis/system_sensitivity
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/CainXuFixedSmallerCode.<stage>.runtime . FormalRV/Audit/CainXuFixedSmallerCode/Resource/Reports/HierarchicalRuntime/CainXuFixedSmallerCode.<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/CainXuFixedSmallerCode.<stage>.runtime . FormalRV/Audit/CainXuFixedSmallerCode/Resource/Reports/HierarchicalRuntime/CainXuFixedSmallerCode.<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --expected-attempts . FormalRV/Audit/CainXuFixedSmallerCode/Resource/Reports/HierarchicalRuntime/CainXuFixedSmallerCode.expected_attempts.json --system-runtime FormalRV/Audit/CainXuFixedSmallerCode/Resource/Runtime/CainXuFixedSmallerCode 50528818244291000 "<where the runtime comes from>" FormalRV/Audit/CainXuFixedSmallerCode/Resource/Runtime/CainXuFixedSmallerCode
```
