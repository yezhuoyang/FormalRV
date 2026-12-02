# PPM: Pauli-product measurement foundations

[FormalRV](../../README.md) · [The `.qppm` language: QParamPPM](../QParamPPM/README.md) · [Pauli rotations](../PauliRotation/README.md) · [Semantics guide](Semantics/README.md)

This folder holds the ground layer under the `.qppm` language: Pauli operators and strings with
phases, sparse Pauli products and the phase-free frame algebra, the ground program IR `PPMProg`, its
stabilizer (Gottesman) and matrix semantics, Clifford and magic-state gadgets built from
measurements, and the measurement fragment of ZX used for lattice surgery. The parametric `.qppm`
syntax (`QParamPPMAST`, [QParamPPM/Ast.lean](../QParamPPM/Ast.lean)) builds on `PPMProg`'s sparse
products; [PauliRotation](../PauliRotation/README.md) lowers rotations to `PPMProg`; `QEC/` uses the
stabilizer programs and the ZX translation for lattice surgery; `Arithmetic/RippleCarryAdder` uses
Gidney's logical AND.

## Example

Measuring a Pauli `P` with outcome `b` applies the projector $`\Pi_b=(I+(-1)^bP)/2`$ (`pauliProj` in
[Semantics/PPMDenote.lean](Semantics/PPMDenote.lean), with the projective-measurement laws
`pauliProj_idem`, `pauliProj_resolution`, `pauliProj_orthogonal`); branch `b` carries the
unnormalized state $`\Pi_b\rho\Pi_b`$, whose trace is the outcome probability. A `T` gate is
teleported through a magic state $`|T\rangle=(|0\rangle+\omega|1\rangle)/\sqrt2`$, $`\omega=e^{i\pi/4}`$:
apply a CNOT from the data to the ancilla and measure the ancilla in `Z`
([Magic/MagicStateTeleport.lean](Magic/MagicStateTeleport.lean)):

```math
\Pi_0\,\mathrm{CNOT}\,(|\psi\rangle\otimes|T\rangle)=\tfrac{1}{\sqrt2}\,T|\psi\rangle\otimes|0\rangle,\qquad
S\,\Pi_1\,\mathrm{CNOT}\,(|\psi\rangle\otimes|T\rangle)=\tfrac{\omega}{\sqrt2}\,T|\psi\rangle\otimes|1\rangle
```

(`t_teleport_outcome_0`, `t_teleport_outcome_1`). Outcome 1 needs the Clifford correction `S`; both
branches leave $`T|\psi\rangle`$ on the data.

## Layout

| Path | What it holds |
|---|---|
| [Syntax/](Syntax/) | [Program](Syntax/Program.lean): the IR `PPMProg` over sparse products `PauliProduct` (statements `measure`, selective measurements, `frame`, parity-conditioned corrections, `record`, `useT`, `useCCZ`). [PauliAlgebra](Syntax/PauliAlgebra.lean): phase-free multiplication `mulF` of the Pauli frame. [PauliSemantics](Syntax/PauliSemantics.lean): Pauli strings with phases (`FormalRV.Framework.PauliSem`). [Core](Syntax/Core.lean): the `FormalRV.BQCode` Pauli strings, the symplectic form and the two-patch [[4,2,2]] surgery data. |
| [Semantics/](Semantics/README.md) | [PPMOperational](Semantics/PPMOperational.lean): the Gottesman update `apply_PPM_pos`/`apply_PPM_neg` on a `StabilizerState`; [PPMSemanticsGeneral](Semantics/PPMSemanticsGeneral.lean): its laws for every state and Pauli; [ProgramSemantics](Semantics/ProgramSemantics.lean): running a `PPMProg` with outcome trace, Pauli frame, records and magic-state counters (`stepStmt`); [LogicalState](Semantics/LogicalState.lean): `PauliString.toMatrix` and the projector laws; [PPMDenote](Semantics/PPMDenote.lean): projectors, corrections and the state-vector denotation `gadgetDenote` of measure-and-correct gadgets. |
| [Rules/](Rules/) | [CliffordPPMRules](Rules/CliffordPPMRules.lean): H, CNOT and S gadgets from measurements on stabilizer states (`hRule_truth_table`); [CliffordConj](Rules/CliffordConj.lean): an ancilla circuit of CNOTs measures its stabilizer; [PPMUpdateInvariants](Rules/PPMUpdateInvariants.lean): the update keeps a valid stabilizer (`apply_PPM_pos_preserves_valid`); [EightTToCCZScheme](Rules/EightTToCCZScheme.lean): seven `T` phases give `CCZ` (`tDecompMat_eq_cczMat`); [ZXStabilizer](Rules/ZXStabilizer.lean): phase-free ZX spiders as measurements, a surgery merge as a ZX diagram (`mergeZX_X_eq_schedule`). |
| [Magic/](Magic/) | [MagicStateTeleport](Magic/MagicStateTeleport.lean): `T` teleportation, above; [GidneyAND](Magic/GidneyAND.lean): T-count of Gidney's measurement-based logical AND. |
| [Compiler/](Compiler/README.md) | [StabProgram](Compiler/StabProgram.lean): free sequences of Pauli measurements and corrections (`StabProgram`, `runProgram`) and the H and CNOT gadgets as programs. |

## Entry points

- `PPMStmt`, `PPMProg`, `PauliProduct` ([Syntax/Program.lean](Syntax/Program.lean)); `mulF` ([Syntax/PauliAlgebra.lean](Syntax/PauliAlgebra.lean)).
- `apply_PPM_pos`, `apply_PPM_neg` ([Semantics/PPMOperational.lean](Semantics/PPMOperational.lean)); `stepStmt` ([Semantics/ProgramSemantics.lean](Semantics/ProgramSemantics.lean)).
- `pauliProj`, `gadgetDenote` ([Semantics/PPMDenote.lean](Semantics/PPMDenote.lean)); `t_teleport_data_is_T` ([Magic/MagicStateTeleport.lean](Magic/MagicStateTeleport.lean)).

## Check

- Every module here is in the default target `lake build FormalRV`.
- One module: `lake build FormalRV.PPM.Magic.MagicStateTeleport` (the example), `lake build FormalRV.PPM.Rules.CliffordPPMRules`.
