# QFT: the inverse quantum Fourier transform

[FormalRV](../../README.md) · [Core](../Core/README.md) · [QPE](../QPE/README.md) · [Shor](../Shor/README.md)

This folder proves that the inverse-QFT circuit used by phase estimation and Shor's algorithm equals the
ideal inverse Fourier matrix at every width, and compiles its phase ladder to Clifford+T with a stated
truncation error. The circuit is a `BaseUCom` from [Core](../Core/README.md) (`QFTinv`, defined in
[QPE/QPE.lean](../QPE/QPE.lean)); the consumers are [QPE](../QPE/README.md) (`QPECorrectness`),
[Shor/PostQFT](../Shor/PostQFT/PostQFTCompletion.lean), the [Descent](../Descent/README.md) passes
(`AQFTCompile`, `ControlledRzCommute`) and the QParam example [ExH_QFT.lean](../QParam/ExH_QFT.lean).
Most modules are in namespace `FormalRV.SQIRPort`.

## Example

On three qubits `IQFT 3` is a bit-reversal swap followed, for each target $`t = 2, 1, 0`$, by the
controlled phases $`R_z(-\pi/2^{j-t})`$ from every control $`j > t`$ and then `H t`
([diagrams/iqft_3qubit.qasm](diagrams/iqft_3qubit.qasm)):

![Three-qubit inverse QFT](diagrams/iqft_3qubit.png)

`iqft_correct` ([IQFTCorrectness.lean](IQFTCorrectness.lean)) states, for every $`n \ge 1`$,

```math
\mathrm{uc\_eval}(\mathrm{IQFT}\ n) = F^{-1}_{2^n},\qquad
\bigl(F^{-1}_{2^n}\bigr)_{y,x} = \frac{1}{\sqrt{2^n}}\, e^{-2\pi i\, x y / 2^n}.
```

Exact circuit correctness, the error of dropping small rotations and the cost of the circuit are
separate statements: the first is here, the second in `AQFTCompile` with
[Core/ApproxQFT.lean](../Core/ApproxQFT.lean), the third in the resource layers.

## Layout

| Path | Holds |
|---|---|
| [IQFTDef.lean](IQFTDef.lean) | `IQFT n`, an alias of the framework's inverse-QFT layer |
| [IQFTDefinitions.lean](IQFTDefinitions.lean) | the ideal matrix `IQFT_matrix`, the circuit pieces (`inverse_qft_phase_ladder`, `bit_reversal_swaps`, `real_QFTinv_layer`), `real_QPE`, and the basis-action helpers of the proofs |
| [IQFTCircuitCorrectness.lean](IQFTCircuitCorrectness.lean), [IQFTCircuitCorrectness/](IQFTCircuitCorrectness/) | one- and two-qubit correctness, the countdown decomposition of the layer and its action on basis states |
| [IQFTRecursiveArbitrary.lean](IQFTRecursiveArbitrary.lean) | correctness at every width by column equality (`uc_eval_real_QFTinv_layer_eq_IQFT_matrix`, `uc_eval_QFTinv_eq_IQFT_matrix`) |
| [IQFTCorrectness.lean](IQFTCorrectness.lean) | the stated result `iqft_correct`, `iqft_wellTyped`, `iqft_correct_verified` |
| [ControlledRzCommute.lean](ControlledRzCommute.lean) | controlled phases are diagonal and commute (`controlled_Rz_comm`); folds of the phase ladder |
| [AQFTCompile.lean](AQFTCompile.lean) | `compileLadder`: drops ladder rotations past a cutoff; Clifford+T for cutoff at most 2 (`compileLadder_isCliffordT`) |
| [diagrams/](diagrams/) | the three-qubit inverse QFT as OpenQASM, its rendering and its input/output note |

## Entry points

- `iqft_correct` ([IQFTCorrectness.lean](IQFTCorrectness.lean)).
- `uc_eval_QFTinv_eq_IQFT_matrix` ([IQFTRecursiveArbitrary.lean](IQFTRecursiveArbitrary.lean)): the same equality for `QFTinv m`, the form QPE and Shor use.
- `compileLadder_isCliffordT` ([AQFTCompile.lean](AQFTCompile.lean)) and `aqft_ladder_error_budget` ([Core/ApproxQFT.lean](../Core/ApproxQFT.lean)).
- `controlled_Rz_comm` ([ControlledRzCommute.lean](ControlledRzCommute.lean)).

## Check

```
lake build FormalRV.QFT.IQFTCorrectness FormalRV.QFT.AQFTCompile FormalRV.QFT.ControlledRzCommute
```
