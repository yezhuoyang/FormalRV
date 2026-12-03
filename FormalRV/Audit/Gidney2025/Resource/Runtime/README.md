# Gidney2025: layer runtimes as longest paths

Each stage has two written files:

- `<stage>.services`: the layer's assumptions, a tick and the exact duration of every primitive in ns, each with the paper line it comes from (`OURS` when the paper states none). No caps, factories or batches: those are System assumptions.
- `<stage>.runtime`: the stage, its input file, the written bound in ns, and how the stage is planned: its paper, its source program (for the Toffoli census), the timed macros run as one unit (at the prog layer, with the service their Toffolis take), reserved tables and specialized inputs. How to set these up for a paper: [docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md).

The bound means: the longest path of the stage's dependency graph at the input, every primitive priced by the services, is at most the bound (`FormalRV.Resource.Runtime.longestPath`; [Resource/Runtime](../../../../Resource/Runtime/)). `HierarchicalRuntime.lean` reads the files and pins the assumptions, the bounds and the table's exact gaps. Whether the complete stage meets its bound is checked by `compiler/analysis/system_sensitivity/hierarchical_runtime` on a certificate of the exact stage; that program coverage is checked by OCaml, not by the Lean kernel. Reports: [`../Reports/HierarchicalRuntime/`](../Reports/HierarchicalRuntime/).

Reproduce from the repository root (OCaml 5.3 on PATH):

```text
dune build --root compiler analysis/system_sensitivity/export_hierarchy.exe
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs both <this folder>/<stage>.runtime . FormalRV/Audit/Gidney2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
compiler/_build/default/analysis/system_sensitivity/export_hierarchy.exe --hrs pin <this folder>/<stage>.runtime . FormalRV/Audit/Gidney2025/Resource/Reports/HierarchicalRuntime/<stage>.json <certificate>
```

`both` plans the stage once, generates the earliest-start certificate, then checks the stored certificate over the same plan with a fresh checker, and writes one report. `pin` writes the checked runtime as the stage's bound and settles the report; `--hrs settle` compares a bound written by hand. `--hrs generate` and `--hrs check` run the two halves separately (a check reuses the plan cached beside the certificate). `--hrs busy <certificate>.plan` gives each program wire's busy time, which explains what a row waits for. The installed `.prog` report was made at `a4861fa9` (a binary built in a worktree of that commit), the `.qppm` and `.qec` reports at `b5ac34d5` (a clean archive), when the stages were regenerated with `S-ACCX-OPEN` (below), and the `.qec` report again at `8689fa57` after the QEC planner fix (2026-10-23, below). A report names its program by the md5 of the program text without carriage returns (`program_md5`), so it checks from a clone with any line endings.

| Stage | Bound (ns) | Hours | Report |
|---|---:|---:|---|
| `.prog` | 14,359,549,500,000 | 3.989 | `Gidney2025.prog.json` |
| `.qppm` | 146,579,474,063,000 | 40.717 | `Gidney2025.qppm.json` |
| `.qec` (cold storage) | 168,614,597,037,000 | 46.837 | `Gidney2025.qec.json` |
| System `D_sys` (strict VM) | 583,201,379,307,414 | 162.000 | `Gidney2025.system.json` (the machine of the seven-audit standard) |

**The planner of 17 November 2026.** The three layer rows were regenerated on 2 December 2026 with `--hrs both` and `--hrs pin` by `export_hierarchy` of 66e31ef6f (a clean archive), after the planner fix of 17 November 2026 ([docs/design/HIERARCHICAL_RUNTIME.md](../../../../../docs/design/HIERARCHICAL_RUNTIME.md), "Known limits": a cut of the stage into units could drop a dependency). They rose by 10.23% (`.prog`, from 3.619 h), 2.44% (`.qppm`, from 39.747 h) and 5.63% (`.qec`, from 44.341 h); the System row, a VM verdict, does not use the planner and is unchanged.

**The instance of 2026-11-02 (feature G25 F02).** The rows are at the residue system of 20,980 primes ([`../Inputs/Instance/`](../Inputs/Instance/README.md)), installed with the owner's approval; at the 2026-10-10 instance's 21,696 primes they were 3.742 h, 41.054 h, 45.854 h and 168.399 h (7.017 d). The four reports were regenerated with `--hrs both` and `--hrs pin` at the closure snapshot BASE7 (15fb22e81), the System listing recompiled by the recipe of record and validated by the VM in strict mode (`../Inputs/Strict_q1054k_shares/`); only the listing's three contract lines change. On the machine of the seven-audit standard ([`../Inputs/Standard/`](../Inputs/Standard/README.md): the standard's 9,450 ns decoder and 1,537 decoders) the System row is 6.750 days.

The per-prime tables `Pmod` and `Pm1` are reserved both ways at every layer. The System row is the written program deadline the compiler derives for the cold-storage QEC program (`derive-contracts`), validated by the VM in strict mode (`--require-specs`); the listing is the audit root's `Gidney2025.sysprog/`; the machine and the verdict are in [`../Inputs/Standard/`](../Inputs/Standard/README.md), the cold `.qec` in [`../Inputs/Strict_q1054k_shares/`](../Inputs/Strict_q1054k_shares/README.md), with the per-block maintenance shares the recipe assumes (routing 8,000 qubits/µs, classical data 20,000 bits/µs).

**Every Toffoli takes one CCZ-type state (2026-10-20).** The `.qppm` is compiled with `S-ACCX-OPEN` ([`docs/design/CCZ_SELECTION_PASS.md`](../../../../../docs/design/CCZ_SELECTION_PASS.md) §8.16). Before it, `gidneyFirst`, the first segment of every Gidney adder, printed its Toffoli as seven `T` injections: the CX after the Toffoli, on its target, had merged away the window's closing quarter, so the window rule did not fire. The success hierarchy below exposed it (its `.qppm` row was ×4,471). The stages, the cold `.qec`, the System listing and these rows were regenerated; the rows were 42.228 h (`.qppm`), 30.883 h (`.qec`) and 7.055 d (System) before.

Units are composed by per-record marks (commit `2da6c34c`): a unit waits only for the earlier accesses of the records it touches. The earlier figures, 50.001 h and 61.302 h, ordered every unit's first record write after every earlier record access. Two defects were fixed with the change. The 14 adder calls the PPM stage places by a shift were moved by the shift in qubits rather than in wires, so they landed on other qubits; with per-record marks they would give 30.886 h, not 42.228 h. At the QEC stage, the frame updates of `gLoop1` and `gLoop3Step` sit in a fan-out loop after the run that decodes the bands they read, and those reads were dropped; they now wait for the decode.

**The paper's estimate is the reported 12.07 h per shot** (l.1215), the attempt its success estimate uses too. The published code does not give it: at the paper's own parameter row (n = 2048: s = 8, ℓ = 21, w₁ = 6, w₃ = 3, w₄ = 5, f = 33, m = 1280) its `total_costs` with the paper's durations (2 ms an addition or a lookup, 1 ms a phaseup) gives 10,759,215 · 2 + 7,565,952 · 2 + 1,586,196 · 1 = 38,236,530 ms (10.62 h); `main4_print_cost_breakdown_table.py` fixes s = 6 (m = 1366, 7 shots) and gives 44,017,744 ms (12.227 h). No nearby parameter set gives 12.07 h. Both hierarchies start from the reported figure.

## Why each row is what it is

- **Program, 3.989 h, against the paper's 12.07 h.** At 25 µs per Toffoli, the 2-ms addition and lookup budgets leave slack on the dependency path.
- **PPM, ×10.21.** Table-controlled writes and fanouts, free in the program, become joint measurements that share the lookup's control qubit.
- **QEC, ×1.15.** The lowering fuses those fanouts into merges that reach many targets at once. Its 371 data blocks were busy 3.9 at a time on average with the planner before 17 November 2026 (`--hrs busy`). Until 2026-10-23 this row was 30.599 h (×0.75): the QEC planner bound the data base `rv_database` to its relocation base, so the `Hot2` and `Cold` blocks the gadgets name through it (389 and 14 references) were not the same wires as the blocks the program names directly (232 and 29), and the dependencies between the two were left out (the same blocks under two names also gave the count of 607). With the data base keyed by its value (`compiler/analysis/system_sensitivity/hierarchical_runtime/qec_plan.ml`, b74939be) the row was 45.854 h at the 2026-10-10 instance; it was 44.341 h at the 2026-11-02 instance and is 46.837 h with the planner of 17 November 2026.
- **System, ×3.46.** The background rounds of the cold blocks and the program share one routing network. With 1,000 instead of 8,000 qubits/µs of routing for each cold block's rounds, the deadline was 11.10 days at the point before.

## Success probability, row by row

The shot count is proved at the `.qppm` layer (`../../Semantic/Compilation/StochasticSuccess.lean`,
`../../Semantic/Validation/PaperPointMultiRun.lean`): `E[N] <= 1/(exp(-Λ)·b)` per useful sample, `Λ`
summed over the `.qppm`'s fault locations at the paper's published rates, and nine useful samples in
`9/(exp(-Λ)·b)` expected runs (`paper_point_expected_runs_fault`). The layers below are assumed to realise these rates; they supply only the time of an attempt,
which fixes the idle locations (every logical qubit, one location per round). Each row changes one
assumption of the row above, so each gap names its cause. The table is `export_hierarchy.exe
--expected-attempts` (ResourceVC `figures/expected_attempts.json`); the paper's own model is [`Gidney2025.success`](Gidney2025.success).

| Row | Λ | Success per useful sample | Expected attempts per useful sample | Gap | Expected time (nine samples) |
|---|---:|---:|---:|---:|---:|
| Paper's estimate |  | 0.9127 | 1.1 |  | 5.0 d |
| Paper's formula, recomputed from its inputs |  | 0.9127 | 1.1 | ×1.00 | 5.0 d |
| Paper's inputs as a stochastic-fault bound | 0.06912 | 0.9129 | 1.1 | ×1.00 | 5.0 d |
| + proved source success | 0.06912 | 0.8634 | 1.16 | ×1.06 | 5.24 d |
| + synthesis (approximation) error | 0.06912 | 0.8634 | 1.16 | ×1.00 | 5.24 d |
| + the `.qppm`'s logical measurements and states | 0.07474 | 0.8586 | 1.17 | ×1.01 | 5.27 d |
| + idle over the full program's longest path | 0.03108 | 0.8969 | 1.12 | ×0.96 | 1.67 d |
| + idle over the PPM program's longest path | 1.018 | 0.3342 | 2.99 | ×2.68 | 45.7 d |
| + idle over the QEC program's longest path | 0.3046 | 0.6823 | 1.47 | ×0.49 | 25.7 d |
| + idle over the System deadline (VM) | 1.040 | 0.3271 | 3.06 | ×2.09 | 186 d |

- **Paper's estimate, recomputed exactly.** `(1 − 10⁻¹⁵)^(6.912·10¹³)` = 0.93322 (1,600 logical qubits
  for 12 hours), printed as 93.3%, times the per-sample factor 9/9.2 (`E(shots)` = 9.2 for nine
  samples): 8397/9200 per useful sample, the paper's 9.86 shots and 4.96 days.
- **The same inputs as a stochastic-fault bound, ×1.00**, apart from the paper's rounding.
- **Proved source success, ×1.06.** A run is a useful sample of the paper's multi-run recovery
  (Ekerå, DCC 2020: its two frequency words compatible with the logarithm, argument below `2^1034`)
  with probability at least 0.9252 (`PaperPointMultiRun.paper_point_useful_mass`, under the paper's
  Assumption 2 for that event), and nine useful samples among any others give the factors
  (`recoverAny_at_point`). The paper assumes 9/9.2 per shot; its linear count `1 − S − ε/S` does not
  follow from the deviation bound (`linear_count_not_implied_at_point`), which is the ×1.06, the authors'
  gap. The classical enumeration's cost is the paper's premise (`MultiRun.EkeraEnumeration`) and adds no
  run. Until 2 November 2026 this row proved one good pair at 1/8 (×7.83, 4.08 years at the System
  row). **Synthesis error, ×1.00:** `E ≤ 6.4·10⁻⁸`.
- **The `.qppm`'s logical errors, ×1.01.** Each of its 782,383,382 Toffolis takes one CCZ-type state
  (`|AutoCCZ>` or `|CCZ>`) at 10⁻¹², Λ 0.0008; its 1.82·10¹¹ logical measurements add 0.0046 and its
  2,849 synthesized `|T>` states 0.0003. This row first exposed our own compilation error: before
  `S-ACCX-OPEN` the `.qppm` kept the 12.0 million Toffolis of `gidneyFirst` as seven-T bodies, 84 million
  `|T>` states at 10⁻⁷ (Λ 8.40), and the row was ×4,471.
- **Idle, each layer.** Every row charges the 415 hot blocks at 10⁻¹⁵ and the 7 cold blocks at
  194·10⁻¹⁵ per 1-µs round for that row's runtime, instead of 1,600 logical qubits for 12 hours. The
  program's longest path (3.99 hours, Λ 0.031 against the paper's 0.069) lowers the bound and shortens
  the attempt; the PPM program (40.7 hours, with its fresh qubits, Λ 1.02) raises it ×2.68, the QEC
  program (46.8 hours) lowers it again (the three rows with the planner of 17 November 2026; before it
  they were 1.51, 49.3 and 24.0 days), and the System deadline (6.75 days, Λ 1.040, of which 0.792 the
  cold blocks) gives 3.06 shots per useful sample: 186 days for nine samples (27.5 runs), against the
  paper's 4.96 days. Of that ×37.4: ×1.06 is the per-sample success the paper's linear count claims and
  the deviation bound does not give, ×13.42 the attempt (6.75 days against 12.07 hours), and
  ×2.64 = exp(1.040 − 0.069) the idle errors of that longer attempt. On the strict point's machine before
  the standard (6.79 days a run, Λ 1.045) the System row was 188 days.
