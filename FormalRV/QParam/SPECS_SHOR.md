# Specification of Shor's algorithm

This document specifies the program `shorProgram`, Shor's order-finding algorithm without optimizations, stage
by stage in the form of [SPEC_NORM.md](SPEC_NORM.md). It also states how the specifications of the two
optimized programs, Gidney and Ekerå 2021 and Gidney 2025, differ from it. The text of the program is in
[SHOR_PROGRAM.md](../Shor/Program/SHOR_PROGRAM.md).

## I. Order finding

`shorProgram` in [ShorFull.lean](../Shor/Program/ShorFull.lean) is parametric in the width `m` of the exponent
register, the width `bits` of the data register, the modulus `N`, the base `a` and its inverse `ainv`.
`shorProgram_shape` states its four stages:

```
prim "npar_H" [m]
for j in 0 ..< m:  ctrl j (embed m (modMulMCP …))
prim "QFTinv" [m]
prim "measure_phase" [m]
```

Only the second stage is a circuit. The other three are names (`prim`), and the canonical lowering refuses
them (F3 in [SPECS.md](SPECS.md)). Their meaning is given by a separate denotation, `denoteU` and
`denoteProbU` in [DenoteU.lean](../Shor/ProgramAdapters/DenoteU.lean):

| Name in the program | Meaning |
|---|---|
| `npar_H` | `BaseUCom.npar_H`, a Hadamard gate on each exponent wire |
| `modMulMCP` | the gates of `Equiv.cModMulMCP`, the modular multiplier |
| `QFTinv` | `BaseUCom.QFTinv`, a circuit of gates that starts with the bit-reversal swaps |
| `measure_phase` | `bornPhaseSum`, the probability that the measured exponent leads to the order |

`shorProgram_skeleton_eq_QPE_var_lsb` proves that the stages compose to the phase-estimation circuit
`QPE_var_lsb`.

### V0. The whole program

- **W.** `BasicSettingRelaxed a r N m bits`: `0 < a < N`, `r` is the order of `a` modulo `N`, `N² < 2^m ≤ 2N²`
  and `N < 2^bits`. `VerifiedCircuitSizing N bits`: `1 ≤ bits` and `2N ≤ 2^bits`. `a · ainv ≡ 1 (mod N)`. The
  order `r` is not a parameter of the program; it belongs to the configuration `ShorCfg` of the theorem.
- **S.** The probability `p` that one run gives the order satisfies `p ≥ κ/(log₂ N)⁴` with `κ = 4e⁻²/π²`:
  `∃ p, denoteProbU cfg shorProgram = some p ∧ p ≥ κ/(log₂ N)⁴`.
- **A.** Every work qubit of the modular exponentiation returns to `|0⟩`.
- **R.** count: `O(n³)` Toffoli | depth: the multiplications are serial | space: `m + bits + 3·bits + 11`
  qubits (`dimOf`). The exponent register is not recycled; the program holds all `m` qubits until the end.
- **N.** moves: the distribution of the outcome is concentrated on useful values | false at: the setting with
  `2^bits ≤ 2N` in place of `N < 2^bits`. Together with `2N ≤ 2^bits` it forces `N` to be a power of two.
- **Lean.** `shorProgram_succeedsU_relaxed` proves `S`, and `shorProgram_succeeds_at_15` applies it to
  `N = 15`, both in [VanillaRelaxed.lean](../Shor/ProgramAdapters/VanillaRelaxed.lean).
  `strict_hyps_force_pow2`, `strict_hyps_exclude_odd` and `strict_capstone_cannot_reach_15` prove `N`.

### V1. Prepare `|0⟩^m |1⟩`

- **W.** the data register has `bits` wires.
- **S.** the data register holds 1 and the exponent register holds 0.
- **A.** none borrowed.
- **R.** count: 1 `X` | depth: 1 | space: `m + bits`.
- **N.** false at: a data register that holds 0, where every product is 0.
- **Lean.** The program contains no such gate. The input state is part of `bornPhaseSum`, so the `X` is not in
  the counts.

### V2. `npar_H`

B1 of [SPECS.md](SPECS.md) at `n := m`, for the unitary that the name stands for: `m` Hadamard gates in depth
1. False at a name that the denotation does not know, which has no meaning (`denoteU_unknown_prim`).

### V3. The controlled multiplications

K1 of [SPECS.md](SPECS.md), with the three conditions of F1 on the call and the condition of D1 on the control
wire. Trip `j` multiplies by `a^(2^(m−1−j)) mod N`. `modMulMCP_toGate` in
[Equiv.lean](../Shor/ProgramAdapters/Equiv.lean) proves, for all sizes, that the multiplier `cModMulMCP` is
the verified gate circuit `modmult_MCP_gate`.

### V4. `QFTinv`

H1 of [SPECS.md](SPECS.md) for the inverse transform. `real_QFTinv_layer` in [QPE.lean](../QPE/QPE.lean)
begins with `bit_reversal_swaps`, so the entry realizes the transform without a remaining permutation.

### V5. `measure_phase`

- **S.** the Born distribution on the exponent register `[0, m)`, and continued fractions from the outcome to
  the order.
- **N.** false at: a measurement of the data register, whose outcome is a power of `a` and not a phase.

### What is not proved

- `denoteProbU` is a second semantics beside the canonical path. No theorem connects the two, so `S` is not a
  statement about the lowered circuit.
- That `cModMulMCP` is the expansion of the library gadget `modMulMCP` is checked by `decide` at 2 and 3 bits
  ([Equiv.lean](../Shor/ProgramAdapters/Equiv.lean)), not proved for all sizes.
- `A` is not stated as a theorem about this program.

Two other forms of the algorithm use circuits for all four stages. `FormalRV.QParamSpec.Programs.shor` carries
the `GadgetSpec` of [SPECS.md](SPECS.md) §5. [Examples/Shor/Shor.prog](../Examples/Shor/Shor.prog) is the
source of the [textbook audit](../Audit/Textbook/README.md), whose
[proofs](../Audit/Textbook/Semantic/README.md) run on the canonical path.

## II. Gidney and Ekerå 2021

Source: [GE2021.prog](../Audit/GidneyEkera2021/GE2021.prog). Proofs:
[Semantic](../Audit/GidneyEkera2021/Semantic/README.md). The specification of each gadget is the `spec` block
in the program.

- **The algorithm is not order finding.** It is the short discrete logarithm of Ekerå and Håstad for
  `N = p·q`. The post-processing is a lattice step that recovers the logarithm; `p` and `q` follow from it. A
  specification in terms of the order `r` describes another algorithm.
- **The exponent has two registers.** The transform acts on each separately. One transform over the joined
  register is a different operator.
- **The registers are encoded.** Residues are stored in the coset representation and additions use carry
  runways, so `S` holds up to an error term in the success probability.

## III. Gidney 2025

Source: [Gidney2025.prog](../Audit/Gidney2025/Gidney2025.prog). Proofs:
[Semantic](../Audit/Gidney2025/Semantic/README.md).

- **The arithmetic is approximate** and runs in a system of residues modulo small primes.
- **The result of the exponentiation is not uncomputed.** It is masked by a random value and measured. `A` is
  therefore a different obligation: the mask makes the discarded value harmless, and the other workspace is
  clean.
- **The success bound has a hypothesis**, the paper's Assumption 2 on masked period finding.

## Comparison

| | Order finding | Gidney and Ekerå 2021 | Gidney 2025 |
|---|---|---|---|
| Recovered number | the order `r` | a short discrete logarithm | a short discrete logarithm |
| Post-processing | continued fractions | lattice | lattice |
| Transform | one, over `m` qubits | one per exponent register, a unitary circuit before the measurement | one per exponent register, measured qubit by qubit |
