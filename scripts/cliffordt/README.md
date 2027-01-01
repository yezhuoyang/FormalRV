# Clifford+T words: generate the certificates and check the errors numerically

[Compiler guide](../../compiler/README.md) · [Logical noise](../../docs/design/LOGICAL_NOISE_LOCATIONS.md) · [Clifford+T policy](../../docs/design/PROG_TO_QPPM_PASSES.md#6-the-cliffordt-policy)

The compiler replaces a rotation by `±π/2^e` with `4 ≤ e ≤ 32` by a finite Clifford+T word, and it drops a
deeper rotation. [`CliffordTCerts.lean`](../../FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean) holds one
word and one error bound `eps` for each depth `e` and each sign: 58 certificates, which the Lean kernel checks
in exact arithmetic. The scripts here find the words and check the errors by means that do not use the proof.
A numerical agreement supports the implementation and does not replace the certificate.

Requirements: Python 3 with `numpy` and `mpmath`, and `pygridsynth` 2.0.0 for `gencerts.py`.

| File | Role |
|---|---|
| `gencerts.py` | Takes a gridsynth word for `exp(∓iπ/2^e Z)`, rewrites it as Pauli rotations of depth ≤ 3, and emits a certificate in dyadic `ℤ[1/2][√(2+√2)]` arithmetic. A Python mirror of the Lean `WordCert.check` rejects a failing certificate before it is written. |
| `indep_words.py` | Reads the words and bounds from `CliffordTCerts.lean` and rebuilds each 2×2 matrix at 60 digits. It fails if an `eps` is below the exact worst-case channel error, the diamond distance `2 sin(Δ/2)`. |
| `iqft_budget.py` | Compares the printed error bound of a windowed Fourier readout with the exact errors. |
| `ExportCirc.lean` | Compiles a 3-qubit QFT-like source through the pass chain, under the Clifford+T policy and under truncation, and writes the two gate-level circuits. |
| `simcirc.py` | Simulates an exported circuit on random inputs with sampled measurements, and compares the state of the data qubits with the exact source unitary. |
| `mutate.py` | Changes or deletes one executed gate at a time and requires the simulator to flag each change. |

## Run the checks

From the repository root. The first check takes a few seconds, the second more than a minute:

```sh
python3 scripts/cliffordt/indep_words.py FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean
python3 scripts/cliffordt/iqft_budget.py FormalRV/Descent/Passes/CliffordT/CliffordTCerts.lean
```

The simulation needs a Lean build. The second argument is the sum of the certified errors, which
`ExportCirc.lean` prints. A third argument sets the number of runs, or of mutants per kind of gate.
`mutate.py` writes `mut.txt` into the current folder, so run it in the scratch folder:

```sh
lake env lean --tstack=4000000 scripts/cliffordt/ExportCirc.lean
cd compiler/_scratch/cliffordt
python3 ../../../scripts/cliffordt/simcirc.py circ_ct.txt 5.03e-9
python3 ../../../scripts/cliffordt/simcirc.py circ_trunc.txt 1.594
python3 ../../../scripts/cliffordt/mutate.py circ_ct.txt 5.03e-9
```

`python3 scripts/cliffordt/gencerts.py 4 32 1e-9 OUT.lean` writes `CliffordTCerts.lean` and
`CliffordTChecks1.lean` to `CliffordTChecks3.lean` into the folder of `OUT.lean`. Give a scratch folder: the
stored files have another namespace and other comments.

## Results

| Check | Result |
|---|---|
| `indep_words.py` | All 58 words hold. The largest `eps` is 9.93·10⁻¹⁰, and each is above the exact error by a relative slack of 4·10⁻¹¹ to 5·10⁻¹⁰. |
| `simcirc.py`, Clifford+T | 9 requests, 3,555 magic-state sites, about 9,400 measurements per run. The worst trace distance to the exact source is 6.2·10⁻¹⁰, and the proved bound is `Σ eps / 2 = 2.5·10⁻⁹`. The simulator's own truncation loses less than 5·10⁻¹³. |
| `simcirc.py`, truncation | The worst trace distance is 0.372, and the proved bound is `Σ 2\|sin θ\|(\|sin θ\| + \|cos θ\|) / 2 = 0.797`. |
| `mutate.py` | 14 of the 15 mutants are flagged. The other one deletes the final `H` on a discarded magic-state ancilla, which does not change the data. |

To work out the truncation bound: the source has six requests of angle `π/32` and three of angle `π/64`. The
terms are 0.2143 and 0.1028, so the sum is `6 · 0.2143 + 3 · 0.1028 = 1.594`, and half of it is 0.797.

## The bound of a windowed readout

A readout with `wExp` bits per window and blocks of `nA` bits makes three requests of depth `d = k + 2` for each
pair of bits at distance `k` in one block. Its specification row prints `within ||Tr_anc(.)||_1 <= E`, where `E`
sums `ctDepthEps d` over the requests:

| Depth `d` | `ctDepthEps d` |
|---|---|
| `d ≤ 3` | 0, because the rotation is exact |
| `4 ≤ d ≤ 32` | The larger `eps` of the two signs' words |
| `d > 32` | `2x(x + 1)` with `x = π/2^d`, for the dropped rotation |

`iqft_budget.py` prints `E` beside three other numbers. `E_unif` charges `2·10⁻⁹` for every request. `Σ exact`
sums the exact error of each request (`2 sin(Δ/2)` of its word, `2 sin x` of a dropped rotation). `true` is the
exact worst case of the whole readout over every input, entangled inputs included.

| exponent qubits | requests | `E_unif` | `E` | `Σ exact` | `true` | `E_unif/true` | `E/true` |
|---|---|---|---|---|---|---|---|
| 6 (`nA = 4`) | 21 | 4.2·10⁻⁸ | 6.22·10⁻⁹ | 6.22·10⁻⁹ | 4.24·10⁻⁹ | 9.9 | 1.47 |
| 7 (`nA = 4`) | 27 | 5.4·10⁻⁸ | 8.51·10⁻⁹ | 8.51·10⁻⁹ | 5.83·10⁻⁹ | 9.3 | 1.46 |
| 8 (`nA = 5`) | 39 | 7.8·10⁻⁸ | 1.42·10⁻⁸ | 1.42·10⁻⁸ | 7.24·10⁻⁹ | 10.8 | 1.96 |
| 8 (`nA = 4`, `wExp = 2`) | 36 | 7.2·10⁻⁸ | 1.24·10⁻⁸ | 1.24·10⁻⁸ | 8.49·10⁻⁹ | 8.5 | 1.47 |
| 9 (`nA = 6`) | 54 | 1.1·10⁻⁷ | 2.22·10⁻⁸ | 2.22·10⁻⁸ | 9.57·10⁻⁹ | 11.3 | 2.32 |
| 10 (`nA = 6`) | 63 | 1.3·10⁻⁷ | 2.61·10⁻⁸ | 2.61·10⁻⁸ | 1.22·10⁻⁸ | 10.3 | 2.13 |
| 10 (`nA = 6`, `wExp = 2`) | 63 | 1.3·10⁻⁷ | 2.61·10⁻⁸ | 2.61·10⁻⁸ | 1.22·10⁻⁸ | 10.3 | 2.13 |
| 1536 (`nA = 1024`, `wExp = 4`) | 1,963,776 | 3.93·10⁻³ | 8.95·10⁻⁵ | 8.95·10⁻⁵ | — | — | — |
| 3072 (`nA = 2048`, `wExp = 4`) | 7,859,712 | 1.57·10⁻² | 1.81·10⁻⁴ | 1.81·10⁻⁴ | — | — | — |
| 3075 (`nA = 2050`, `wExp = 5`) | 7,875,075 | 1.58·10⁻² | 1.81·10⁻⁴ | 1.81·10⁻⁴ | — | — | — |

- `E` equals `Σ exact` to three digits, because the certificates are tight and `2x(x + 1)` is within a factor
  `1 + 10⁻⁹` of `2 sin x`.
- The rest between `E` and `true` is the triangle inequality: errors of different requests do not add in full.
- At 3,072 exponent qubits, 96.5% of the requests are deeper than 32 and are dropped. A uniform charge is far
  above their error of about `2π/2^d`, so `E_unif` is 87 times `E`.
