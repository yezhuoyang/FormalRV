# From operation counts to a logical-error budget

[Project overview](../../README.md) · [Compiler guide](../../compiler/README.md) · [Noise model](../../docs/design/LOGICAL_NOISE_LOCATIONS.md)

[noise_counts.py](noise_counts.py) evaluates the named `N_L` and `N_T` expressions
in a `.qppm` artifact's `noise` block. It does not simulate physical noise or derive
an error rate from a code distance.

## The calculation

For artifacts using this two-rate count interface,

```math
L=p_LN_L+p_TN_T+p_IN_I.
```

`N_L` counts charged logical measurements and Y-state preparations; `N_T` counts
charged magic-state preparations. `N_I` is an externally supplied idle-location
count. The transported outcome bound loses `L`; its trace-norm error bound gains
`2L`. A synthesis budget `E` is separate.

For an illustrative calculation, take `N_L = 1000`, `N_T = 10`, `N_I = 2000`,
and rates `pL = 1e-6`, `pT = 1e-5`, `pI = 1e-7`. Then `L = 0.0013` and
`2L = 0.0026`. These are example inputs, not a paper calibration.

## Run it

Command template, from the repository root; replace `ARTIFACT.qppm` with the
complete stage path and `POINT.json` with a JSON object assigning its scalar parameters:

```sh
python3 scripts/noise/noise_counts.py ARTIFACT.qppm POINT.json --tables ones --pL 1e-6 --pT 1e-5 --pI 1e-7 --NI 2000
```

| Input | Meaning |
|---|---|
| `--tables ones` | Take every tested table bit as set; intended as the conservative table setting for these count functions |
| `--tables half` | Average the table-bit branches with equal weights; an average is not a worst-case certificate |
| `--pL`, `--pT` | Both must be supplied to print `L` |
| `--pI`, `--NI` | Idle rate and idle-location count; both default to zero, which omits idle error |

The evaluator memoizes calls using the arguments that affect the count and
multiplies binder-independent loops by their trip count. It reads complete stages
through the shared program reader. Its synthesis tables match the policy described
in [CliffordTNoise.lean](../../FormalRV/Descent/Passes/CliffordT/CliffordTNoise.lean);
recheck that correspondence if the policy changes.

## What the result establishes

This is a numerical evaluation of expressions printed by the compiler. The
[compiler's count emitter](../../compiler/lib/prog_to_qppm/noise_count.ml) and the
[Lean count proof](../../FormalRV/Descent/Passes/Noise/NoiseRender.lean) provide different
parts of the argument; a Python total alone is not that proof.

Historical September counts used earlier artifacts and an older success bound.
They must not be substituted into the current paper specifications. In particular,
current GE2021 and CainXu2026 printed specifications use an Ekerå–Håstad
recoverability bound, with synthesis and located-noise losses subtracted.
Use each [paper's semantic index](../../FormalRV/Audit/README.md) for the exact hypotheses.
A paper-scale hardware success claim still needs justified rates and a matching idle count.
