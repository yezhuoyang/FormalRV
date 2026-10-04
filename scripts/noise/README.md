# Logical-error counts of the paper artifacts

`noise_counts.py` evaluates the step counts `N_L`, `N_T` that a paper artifact's global `noise`
block declares, and the program row's logical-error term `(1 + pL)^N_L · (1 + pT)^N_T − 1`.

The block is printed by `compiler/lib/noise_count.ml` and read by
`FormalRV/QParamSpecPPM/NoiseSurface.lean`. The theorem that the counts bound the instantiated
program is `renderLin_sound` (`FormalRV/Descent/Passes/NoiseRender.lean`), used by each paper's
`artifact_meets_printed_spec` (`FormalRV/Audit/*/Semantic/Compilation/PrintedSpec.lean`).

Usage: `noise_counts.py ARTIFACT.qppm POINT.json [--tables ones|half] [--pL x --pT y [--pI z --NI v]]`. With rates it prints the located sum `L = pL·N_L + pT·N_T + pI·N_I` the rows now print (outcomes `- L`, trace norm `+ 2L`); `N_I` is the number of idle locations, which the schedule must supply. The block is read by name, so the older product-form block reads too.

- `N_L` counts the steps charged `pL`: logical measurements and `|Y+>` preparations, those under a
  `when` included. `N_T` counts distilled magic states, charged `pT`.
- A synthesis request of depth `d` is charged `synthBits[d]` and `tSynth[d]`. The script uses the
  smallest values the theorem allows, the Clifford+T policy's `ctDepthL d` and `ctDepthT d`.
- Two count functions read lookup-table bits: a set bit costs 9 steps charged `pL`.
  `--tables ones` sets every bit (the worst case over all tables). `--tables half` averages over
  uniformly random tables, the expected count for a random modulus.
- Calls are memoised on the arguments the count depends on (a fixpoint relevance analysis). A loop
  body independent of its binder is multiplied by the trip count.

## Validation

At a small GE2021 point (`bits = 12`, `wExp = wMul = 2`, `numMults = 4`, all-ones tables), Lean's
direct count of the instantiated program, `(inst …).map (reqCountL · ctDepthL)` over 1,084,121
ground instructions, gives `N_L = 908118`, `N_T = 52590`. The script's evaluation of the printed
count functions gives the same two numbers.

## Results (2026-09-27)

RSA-2048-sized points (random odd 2048-bit `N`, `nA = 2048`, 3072 exponent bits, `wExp = 4`,
`wMul = 5`, `cm = 32`):

| artifact | tables | `N_L` | `N_T` |
|---|---|---|---|
| `GE2021` | random | 6.28·10¹² | 2.15·10¹⁰ |
| `GE2021` | all ones | 1.23·10¹³ | 2.15·10¹⁰ |
| `CainXu2026` | random | 6.87·10¹² | 9.47·10¹⁰ |
| `CainXu2026` | all ones | 1.29·10¹³ | 9.47·10¹⁰ |

The lookup tables dominate `N_L`: every set table bit is a controlled write, compiled to 9 logical
measurements.

The logical-error term of `GE2021` (random tables; all-ones in brackets). The printed bound is
non-vacuous when the term is below `1/16 − E = 0.0623`. `CainXu2026` makes 4.4 times as many
magic states and needs `pT ≲ 10⁻¹³`: its term is 0.017 (0.023) at `pL = 10⁻¹⁵`, `pT = 10⁻¹³`, and
0.11 (0.11) at `pT = 10⁻¹²`.

| `pL` \ `pT` | 10⁻¹¹ | 10⁻¹² | 10⁻¹³ |
|---|---|---|---|
| 10⁻¹⁴ | 0.32 (0.40) | 0.088 (0.16) | 0.067 (0.13) |
| 10⁻¹⁵ | 0.25 (0.26) | 0.028 (0.035) | 0.0085 (0.015) |
| 10⁻¹⁶ | 0.24 (0.24) | 0.022 (0.023) | 0.0028 (0.0034) |

`pL` bounds one logical step's error on the whole machine, including the idle qubits during that
step, and the PPM program runs its steps one at a time. So `pL` is a per-step rate for the whole
machine, not a per-patch rate.
