# QPE: quantum phase estimation and controlled gates

[FormalRV](../../README.md) · [Core](../Core/README.md) · [QFT](../QFT/README.md) · [Shor](../Shor/README.md)

This folder defines the phase-estimation circuit and proves what it outputs: on a common eigenstate of
an oracle family it produces the ideal phase-register state, and the analytic amplitude of each outcome
is bounded below. It also proves the semantics of controlled gates and of the control compiler, which
many layers reuse: `ControlledGates` is imported by the QParam specification logic, the `.qppm` CCZ
teleport, [Descent](../Descent/README.md) and the examples. The oracle is a black box with an
eigenvalue hypothesis; [Shor](../Shor/README.md) instantiates it with modular multiplication
(`Shor/PostQFT`) and the two-register discrete-logarithm bound (`Shor/DiscreteLog`) uses `QPETwoNearest`.

## Example

Three measurement qubits estimate the phase $`\theta = 1/8`$ of $`U = R_z(2\pi\theta)`$ on its
eigenstate $`|1\rangle`$: Hadamards, the controlled powers $`U^{2^i}`$, then the inverse QFT
([diagrams/qpe_phase_3qubit.qasm](diagrams/qpe_phase_3qubit.qasm)).

![Three-qubit phase estimation](diagrams/qpe_phase_3qubit.png)

Since $`\theta = 1/2^3`$ exactly, the outcome $`y = 1`$ has probability 1 (`qpe_prob_eq_one_of_exact`).
For a general phase, with $`q_m(y,\theta)`$ the probability of outcome $`y`$ on $`m`$ qubits
([QPEAmplitude.lean](QPEAmplitude.lean), [QPETwoNearest.lean](QPETwoNearest.lean)):

```math
\bigl|2^m\theta - y\bigr| \le \tfrac12 \;\Rightarrow\; q_m(y,\theta) \ge \frac{4}{\pi^2},
\qquad
y \le 2^m\theta \le y+1 \;\Rightarrow\; q_m(y,\theta) + q_m(y+1,\theta) \ge \frac{8}{\pi^2}.
```

## Layout

| Path | Holds |
|---|---|
| [QPE.lean](QPE.lean) | `controlled_Rz`, the inverse-QFT pieces, `QFTinv`, `controlled_powers` and the circuit `QPE k n c` |
| [ControlledGates.lean](ControlledGates.lean) | controlled gates equal `pad_ctrl` of their targets (`uc_eval_controlled_Rz_eq_pad_ctrl`); `uc_eval_control_eq_proj_decomp`, the semantics of the control compiler |
| [ControlCompileAdequacy.lean](ControlCompileAdequacy.lean) | `control_compile_adequate` on the wire footprint; the hand-written controlled phase equals the compiled one |
| [ControlCompileChannel.lean](ControlCompileChannel.lean) | the channel of `Com.control?` on whole programs (`channelDecomp_control?`, `c_eval_control?_eq`) |
| [PhaseKickback.lean](PhaseKickback.lean), [PhaseKickback/](PhaseKickback/) | the controlled-powers cascade on a common eigenstate, control/data factorisation through `kron_vec`, and the pre-QFT state in Fourier form (`QPE_pre_QFT_on_eigenstate`) |
| [QPECorrectness.lean](QPECorrectness.lean) | QPE on an abstract oracle family yields `qpe_phase_state m θ ⊗ ψ` (`qpe_on_eigenstate_correct`) |
| [QPEAmplitude.lean](QPEAmplitude.lean) | `qpe_amp`, `qpe_prob`, the exact-phase case and the peak bound `qpe_prob_peak_bound` |
| [QPETwoNearest.lean](QPETwoNearest.lean) | the two nearest estimates: `qpe_prob_two_nearest`, `qpe_prob_two_nearest_mod` |
| [diagrams/](diagrams/) | the three-qubit example as OpenQASM, its rendering and its input/output note |

## Entry points

- `qpe_on_eigenstate_correct` ([QPECorrectness.lean](QPECorrectness.lean)): for a well-typed oracle family with eigenvalues $`e^{2\pi i 2^i\theta}`$, the circuit maps $`|0^m\rangle\otimes\psi`$ to the ideal phase state $`\otimes\,\psi`$.
- `qpe_prob_peak_bound` ([QPEAmplitude.lean](QPEAmplitude.lean)) and `qpe_prob_two_nearest` ([QPETwoNearest.lean](QPETwoNearest.lean)).
- `uc_eval_control_eq_proj_decomp` ([ControlledGates.lean](ControlledGates.lean)) and `control_compile_adequate` ([ControlCompileAdequacy.lean](ControlCompileAdequacy.lean)): $`\mathrm{uc\_eval}(\mathrm{control}\ q\ u) = P_0^{(q)} + P_1^{(q)}\,\mathrm{uc\_eval}(u)`$ for a well-typed $`u`$ whose support does not contain $`q`$.
- `c_eval_control?_eq` ([ControlCompileChannel.lean](ControlCompileChannel.lean)).

`QPETwoNearest` is outside the default target; it is built by `FormalRV.Targets.IonQ` and `FormalRV.Targets.IonQFixed`.

## Check

```
lake build FormalRV.QPE.QPECorrectness FormalRV.QPE.QPEAmplitude FormalRV.QPE.ControlCompileChannel
lake build FormalRV.QPE.QPETwoNearest
```
