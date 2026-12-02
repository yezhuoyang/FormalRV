# PauliRotation: the Pauli-rotation IR and its lowering to PPM

[FormalRV](../../README.md) · [PPM foundations](../PPM/README.md) · [The `.qppm` language: QParamPPM](../QParamPPM/README.md) · [Compiler guide](Compiler/README.md) · [Gadgets guide](Gadgets/README.md)

This folder defines the Pauli-rotation IR, the layer between gate circuits and Pauli-product
measurement programs: a rotation $`e^{-i\theta P}`$ about a sparse Pauli product $`P`$ at an angle
$`\theta\in\{\pi,\pi/2,\pi/4,\pi/8\}`$, grouped into layers of pairwise commuting rotations. It
compiles the reversible `Gate` IR into rotations with explicit global phases, schedules rotations into
parallel layers, lowers each rotation to a ground `PPMProg` ([PPM](../PPM/README.md)) through `|Y⟩`
and `|T⟩` teleport blocks, and proves each step on every measurement branch. It also gives the
rotation T-counts of the arithmetic gadget families. The symbolic gate dictionary of `.qppm`
([QParamPPM/DictBridge.lean](../QParamPPM/DictBridge.lean)), the root-level compilers of
[Descent](../Descent/README.md), and the QEC and `Compile` proofs consume it. A layer counts parallel
logical depth, not machine time.

## Example

`CCZ` is seven $`\pi/8`$ rotations about the `Z` products of its three wires, `cczGate a b c` in
[Compiler/GateDictionary.lean](Compiler/GateDictionary.lean): $`+\pi/8`$ on $`Z_a, Z_b, Z_c`$,
$`-\pi/8`$ on $`Z_aZ_b, Z_aZ_c, Z_bZ_c`$, $`+\pi/8`$ on $`Z_aZ_bZ_c`$. `ccz_rots_denote`
([Correctness/CCZRow.lean](Correctness/CCZRow.lean)) proves, for $`a<b<c<n`$,

```math
\prod_{\emptyset\neq S\subseteq\{a,b,c\}} e^{-i(-1)^{|S|+1}\frac{\pi}{8}Z_S} \;=\; e^{-i\pi/8}\,\mathrm{CCZ}_{abc}.
```

All seven axes are `Z`-type and commute, so `cczLayer` puts them in one layer; `Rot.denote_swap`
([Semantics/CommBridge.lean](Semantics/CommBridge.lean)) is the exchange rule behind such reorderings:
rotations whose axes commute syntactically (`commF`) swap without changing the matrix. On a machine,
commuting rotations can still compete for the same qubits or factory, which the system layer schedules.

## Layout

| Path | What it holds |
|---|---|
| [Syntax.lean](Syntax.lean) | `RAngle`, `Rot`, `RotLayer`, `RotProg` (a list of layers) and the commutation test `commF`. |
| [Semantics/](Semantics/) | [Core](Semantics/Core.lean): `rotOf`, `axisMat`, `Rot.denote`, reusing the PPM matrix layer; [CommBridge](Semantics/CommBridge.lean): `axisMat_comm_of_commF`, `Rot.denote_swap`; [BasisAction](Semantics/BasisAction.lean): axis matrices on basis states, the X and CX rows. |
| [Compiler/](Compiler/README.md) | [GateDictionary](Compiler/GateDictionary.lean): standard gates as rotations; [GateBridge](Compiler/GateBridge.lean): `Gate` IR to rotations (`gateRots`); [Scheduler](Compiler/Scheduler.lean): ASAP layering (`scheduleList_denote`); [QFTLadder](Compiler/QFTLadder.lean): banded inverse QFT and QPE; [ToPPM/](Compiler/ToPPM/): lowering `lowerRot`, `lowerFlat` to `PPMProg` with branch semantics, the π/4 and π/8 teleport blocks, `lowerFlat_denote` and `lowerGate_denote`. |
| [Correctness/](Correctness/) | Dictionary rows with explicit global phases (single-qubit, CX, CCZ, CCX, controlled-S†), their assembly `gateRots_denote_applyNat`, rotation identities over abstract involutions, and the end-to-end Shor/QPE circuit shape ([ShorEndToEnd](Correctness/ShorEndToEnd.lean), with the instance `shor15_schedule_denote`). |
| [Gadgets.lean](Gadgets.lean), [Gadgets/](Gadgets/README.md) | Arithmetic families compiled through `GateBridge` with their rotation T-counts: Cuccaro and Gidney adders, modular adders, modular multipliers, modular exponentiation, QROM lookups, windowed arithmetic. |

## Entry points

- `Rot`, `RotProg`, `commF` ([Syntax.lean](Syntax.lean)); `Rot.denote` ([Semantics/Core.lean](Semantics/Core.lean)); `Rot.denote_swap` ([Semantics/CommBridge.lean](Semantics/CommBridge.lean)).
- `gateRots` ([Compiler/GateBridge.lean](Compiler/GateBridge.lean)) and `gateRots_denote_applyNat` ([Correctness/Assembly.lean](Correctness/Assembly.lean)).
- `lowerFlat_denote` ([Compiler/ToPPM/Induction.lean](Compiler/ToPPM/Induction.lean)) and `lowerGate_denote` ([Compiler/ToPPM/GadgetLowering.lean](Compiler/ToPPM/GadgetLowering.lean)): on every branch, the lowered PPM program applied to the data and its ancillas is a branch scalar times the gate, up to its global phase.

## Check

- Every module here is in the default target `lake build FormalRV`.
- One module: `lake build FormalRV.PauliRotation.Correctness.CCZRow` (the example), `lake build FormalRV.PauliRotation.Correctness.ShorEndToEnd`.
