# Clifford+T synthesis certificates

[Compiler guide](../../compiler/README.md) · [Logical-noise counts](../noise/README.md)

These tools produce the word certificates behind `FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean`.
They also check the proved synthesis error numerically, by means independent of the proof. The
design and results are in [PROG_TO_QPPM_PASSES.md](../../docs/design/PROG_TO_QPPM_PASSES.md), §6.

Requirements: Python 3 with `numpy`, `mpmath` and `pygridsynth` 2.0.0.

| File | Role |
|---|---|
| `gencerts.py` | Generates `CliffordTCerts.lean` and `CliffordTChecks1–3.lean`. For each depth `e` from 4 to 32 and each sign, it takes a gridsynth word for `exp(∓iπ/2^e Z)` and rewrites it as Pauli rotations of depth ≤ 3. It then emits an exact certificate in dyadic `ℤ[1/2][√(2+√2)]` arithmetic. A Python mirror of the Lean `WordCert.check` rejects any failing certificate before it is written. Usage: `gencerts.py EMIN EMAX EPS OUT.lean [NAMESPACE]`. |
| `indep_words.py` | Reads the codes and bounds straight from `CliffordTCerts.lean` and rebuilds each word's 2×2 matrix at 60 digits. It computes the word's exact worst-case channel error, the diamond distance `2 sin(Δ/2)`. It fails if any certified `eps` is below that value. |
| `ExportCirc.lean` | Compiles a 3-qubit QFT-like source through the pass chain, under the Clifford+T policy and under truncation. It writes the gate-level circuits (`Circ.toBaseCom` semantics) to `compiler/_scratch/cliffordt/`. Run from the repository root with `lake env lean --tstack=4000000`. |
| `simcirc.py` | Simulates an exported circuit and compares the data qubits' state with the exact source unitary, over random inputs and sampled measurement trajectories. Usage: `simcirc.py CIRCUIT SUM_EPS [RUNS]`. |
| `iqft_budget.py` | The printed bound of the windowed readout of `GE2021`/`CainXu2026`, against the chain's certified budget, the exact per-request errors, and (up to 9–10 exponent qubits) the exact worst-case error of the whole readout built from the policy's words. Usage: `iqft_budget.py CliffordTCerts.lean`. |
| `mutate.py` | Negative controls. It applies single-gate mutations at executed lines of the circuit and requires the simulator to flag each one. Usage: `mutate.py CIRCUIT SUM_EPS [N_EACH]`. |

## Reproduce the word check

From the repository root, with the dependencies above installed:

```sh
python3 scripts/cliffordt/indep_words.py FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean
```

A small rotation is replaced by a finite Clifford+T word. The checker compares
its matrix to the target rotation; the Lean certificate checks an exact algebraic
error bound. Numerical agreement supports the implementation but is not a substitute
for the kernel-checked certificate.

## Historical measurements (2026-09-26–27)

These figures describe the artifacts and success-bound convention used then.
They are not a fresh run or the current full-paper success probability.

Results (2026-09-26):

| Check | Result |
|---|---|
| `indep_words.py` | All 58 words hold: every certified `eps` is at least the exact error, with relative slack 4·10⁻¹¹ to 5·10⁻¹⁰. The certificates are tight, not merely sound. |
| `simcirc.py`, Clifford+T | 9 requests, 3,555 magic-state sites, about 9,400 measurements per run. The worst trace distance to the exact source is 6.2·10⁻¹⁰. The proved bound is `Σ eps / 2 = 2.5·10⁻⁹`. The simulator's own truncation loss is below 5·10⁻¹³. |
| `simcirc.py`, truncation | The worst trace distance is 0.372. The proved bound is 0.797 (`Σ 2|sin θ|(|sin θ| + |cos θ|) / 2`, 2026-09-27; it was 1.47 under the earlier `4|sin θ|` charge). |
| `mutate.py` | 14 of the 15 mutants are flagged. The one exception deletes the final `H` on a discarded magic-state ancilla, which is equivalent to the original. |

Tightness of the printed readout bound (2026-09-27, `iqft_budget.py`). `E` is the printed
`within ||Tr_anc(.)||_1 <= E` with `synthEps[d] = ctDepthEps d`, the binding
`artifact_meets_printed_spec` takes: `0` for `d ≤ 3`, the larger of the two signs' word
certificates for `4 ≤ d ≤ 32`, and `2x(x + 1)`, `x = π/2^d`, for a dropped rotation. `E_unif` is the
earlier binding, every entry `2·10⁻⁹`. `Σ exact` sums each request's exact error (`2 sin(Δ/2)` of
its word, `2 sin x` of a dropped rotation). `true` is the exact worst case of the whole readout over
every input, entangled inputs included (`2 sin(D/2)` of the readout's error unitary).

| exponent qubits | requests | `E_unif` | `E` | `Σ exact` | `true` | `E_unif/true` | `E/true` |
|---|---|---|---|---|---|---|---|
| 6 (`nA = 4`) | 21 | 4.2·10⁻⁸ | 6.22·10⁻⁹ | 6.22·10⁻⁹ | 4.24·10⁻⁹ | 9.9 | 1.47 |
| 7 (`nA = 4`) | 27 | 5.4·10⁻⁸ | 8.51·10⁻⁹ | 8.51·10⁻⁹ | 5.83·10⁻⁹ | 9.3 | 1.46 |
| 8 (`nA = 5`) | 39 | 7.8·10⁻⁸ | 1.42·10⁻⁸ | 1.42·10⁻⁸ | 7.24·10⁻⁹ | 10.8 | 1.96 |
| 8 (`wExp = 2`) | 36 | 7.2·10⁻⁸ | 1.24·10⁻⁸ | 1.24·10⁻⁸ | 8.49·10⁻⁹ | 8.5 | 1.47 |
| 9 (`nA = 6`) | 54 | 1.1·10⁻⁷ | 2.22·10⁻⁸ | 2.22·10⁻⁸ | 9.57·10⁻⁹ | 11.3 | 2.32 |
| 10 (`nA = 6`) | 63 | 1.3·10⁻⁷ | 2.61·10⁻⁸ | 2.61·10⁻⁸ | 1.22·10⁻⁸ | 10.3 | 2.13 |
| 10 (`wExp = 2`) | 63 | 1.3·10⁻⁷ | 2.61·10⁻⁸ | 2.61·10⁻⁸ | 1.22·10⁻⁸ | 10.3 | 2.13 |
| 1536 (`nA = 1024`, `wExp = 4`) | 1,963,776 | 3.93·10⁻³ | 8.95·10⁻⁵ | 8.95·10⁻⁵ | — | — | — |
| 3072 (`nA = 2048`, `wExp = 4`) | 7,859,712 | 1.57·10⁻² | 1.81·10⁻⁴ | 1.81·10⁻⁴ | — | — | — |

- The bound was not violated in these recorded checks.
- `E` equals `Σ exact` to three digits at every point. The word certificates are tight (relative
  slack below 5·10⁻¹⁰), and the dropped-rotation charge `2x(x + 1)` is within `1 + 10⁻⁹` of
  `2 sin x`. So `E` is the sum of the requests' exact errors.
- What is left between `E` and `true` is the triangle inequality over requests: errors of
  different requests do not add in full. A bound that sums per-request errors cannot remove it.
- At paper scale, 96.5% of the requests are rotations deeper than `2⁻³²`, which the policy drops.
  The uniform `2·10⁻⁹` charged each of them far more than its `≈ 2π/2^d`; `E_unif` is 87 times `E`
  there. Under the historical `1/16` source-success bound, the 3072-bit estimate went from `Pr ≥ 0.047` to `Pr ≥ 0.0623`.
- The certified words are at most 9.9·10⁻¹⁰, and depth-3 requests are exact.

Current GE2021 and CainXu2026 source specifications use the stronger
Ekerå–Håstad recoverability expression. See their [semantic audit pages](../../FormalRV/Audit/README.md)
for its hypotheses; the old `1/16` calculation above is retained only to explain
the recorded synthesis-budget comparison.
