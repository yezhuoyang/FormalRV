# QEC: codes, extraction circuits and lattice surgery

[FormalRV](../../README.md) · [The .qec language](../QParamQEC/README.md) · [Compiler proofs](../Compile/README.md) · [Code map](../../docs/codemap/README.md)

This folder is the code library under the `.qec` layer: stabilizer and CSS codes with their GF(2)
algebra, the rotated surface and lifted-product families, syndrome-extraction circuits, and
lattice-surgery gadgets with their ideal semantics. The `.qec` language ([QParamQEC](../QParamQEC/README.md))
reads its codes and resource model from here, and the compiler proofs ([Compile](../Compile/README.md))
use the code algebra and the canonical surgery semantics. Every result is ideal: measurements are
projective, there is no noise and no decoder accuracy, and a declared distance is not proved to be the
minimum logical weight.

## Example

The rotated surface code at distance 3, $`[[9,1,3]]`$, is `rotatedSurface 3` in
[Codes/Surface/RotatedSurface.lean](Codes/Surface/RotatedSurface.lean); `rotatedSurface3_valid` checks
by `decide` that its check matrices are well shaped and satisfy the CSS condition $`H_X H_Z^{T} = 0`$
over GF(2).

The compiler measures a logical Pauli product $`P`$ by lattice surgery: it prepares one helper qubit in
$`|+\rangle`$, measures $`P \otimes X`$ and $`I \otimes X`$ (the merge), then measures the helper in $`Z`$
and discards it (the split). `run_eq_source` in [Semantics/CanonicalSurgery.lean](Semantics/CanonicalSurgery.lean)
proves that outcome $`b`$ of this protocol, with its XOR readout, is the source branch

```math
\rho \;\mapsto\; M_b\,\rho\,M_b, \qquad M_b = \tfrac12\bigl(I + (-1)^b P\bigr),
```

for every input, including data entangled with spectators. `runExtracted_eq_source` and its variants
give the same branch when the checks are extracted by check ancillas and repeated for several rounds.

## Layout

| Path | What it holds |
|---|---|
| top-level `*.lean` | Code algebra: CSS codes ([CSSCode](CSSCode.lean), with `valid` and `syndrome_circuit_implements_code`), general stabilizer codes ([StabilizerCode](StabilizerCode.lean)), GF(2) linear algebra and rank (`GF2Linear`, `GF2Linearity`, `GF2Rank`, `GF2Tabulate`, `GF2Witness`, `LDPCMatrix`, `LDPCWeight`, `BasisCodec`), logical operators (`Logical`, `LogicalFinder`, `CodeDimension`, `LogicalMeasurementGeneral`), code constructions and instances (`CodeBuilders`, `FrontendAlgebraic`, `Instances`, `QECCodeInstances`, `BBCssCondition` with the CSS condition of every bivariate-bicycle code, `LPCssCondition`, `LPInstancesValid`), and the addressing of logical qubits inside code blocks (`Addressing`, `BlockAddressing`). New code definitions and bases go here or in `Codes/`. |
| [Codes/](Codes/README.md) | Code families: `Surface/` (rotated surface code, its logicals, its check count and its check weights at every distance), `LiftedProduct/` (the LP family, certified logical bases, imported bases for LP16/20/24/Proc/Tiny, check counts, the surgery cost model), and `BB18.qec/` (the $`[[248,10,18]]`$ bivariate bicycle code as a `.qec` `codes:` declaration, read by `compiler/test/qppm_to_qec/merged_code_tests.ml`). |
| `Circuit/` | The physical-circuit IR over virtual qubits (`PhysCircuit`), syndrome-extraction circuits built from check matrices (`SyndromeExtraction`), what they measure (`CircuitSemantics`) and their counts (`ExtractionCount`). |
| [LatticeSurgery/](LatticeSurgery/README.md) | Surgery gadgets on qLDPC and surface codes: the structural verifier (`LDPCSurgery`), operational correctness (`SurgeryCorrect`, `surgery_implements_logical_measurement`), canonical X and Z gadget builders, readout, schedules, worked surface and Steane gadgets, and Stim emission of a gadget's merged-code syndrome circuit (`StimEmit`). |
| `Semantics/` | Ideal semantics: the canonical single-ancilla merge and split (`CanonicalSurgery`), the Pauli-product measurement instrument (`PPMInstrument`), the symplectic batch-gadget verifier, batch surgery and rank, parallel PPM on the `lp15` code, and the grouping of commuting measurements into layers (`LayerSchedule`, `PPMLayerCompat`). |
| [LogicalLayout/](LogicalLayout/README.md) | Numbering and labeling of the logical qubits of declared blocks, multi-block merges and magic-state consumption, and patch layouts compiled to physical circuits. |
| [Gidney21/](Gidney21/README.md) | Rotated-surface merges, verified at every distance with instances at $`d = 3`$ and $`d = 27`$, and the semantic correctness of a surgery logical measurement. |
| `Time/` | Logical-cycle time of a QEC schedule (`LogicalCycle`). |
| `Syscall/`, `SyscallStudy/` | The PPM system-call contract (`PPMContract`) and the calibration of the parametric system-call cost model against verified surgery (`Calibration`). |
| `Kernel/`, `Parametric/` | Legacy: the earlier `.qec` program objects `QECProg` (`Kernel/Syntax`) and `QecProgS` (`Parametric/Syntax`) with their resource, execution and system-call models and a textbook Shor study (`Kernel/Shor*`). `QParamQEC.File`, `QParamSpecQEC` and `FormalRV/System` still import them; new code does not go here. |

## Entry points

- `CSSCode`, `CSSCode.valid` and `CSSCode.syndrome_circuit_implements_code` (for a well-shaped code, the
  measured stabilizers form a valid stabilizer code exactly when the CSS condition holds) in
  [CSSCode.lean](CSSCode.lean).
- `rotatedSurface` in [Codes/Surface/RotatedSurface.lean](Codes/Surface/RotatedSurface.lean); the
  lifted-product family and its certified logical bases in
  [Codes/LiftedProduct/LPFamily.lean](Codes/LiftedProduct/LPFamily.lean) and
  [Codes/LiftedProduct/LPLogicalBasis.lean](Codes/LiftedProduct/LPLogicalBasis.lean).
- `run_eq_source` and `runExtracted_eq_source` in [Semantics/CanonicalSurgery.lean](Semantics/CanonicalSurgery.lean),
  used by `QecSemantics` in [Compile/Passes](../Compile/Passes/README.md).
- `decode_reads_product` in [Semantics/PPMInstrument.lean](Semantics/PPMInstrument.lean).
- `surgery_implements_logical_measurement` in [LatticeSurgery/SurgeryCorrect.lean](LatticeSurgery/SurgeryCorrect.lean).

## Check

```
LEAN_NUM_THREADS=2 lake build FormalRV.QEC.CSSCode FormalRV.QEC.Semantics.CanonicalSurgery FormalRV.QEC.LatticeSurgery.SurgeryCorrect
LEAN_NUM_THREADS=2 lake build FormalRV.Targets.Textbook
```

The default target (`lake build`) builds most modules here. Most of `Semantics/`,
`Codes/LiftedProduct/LPLogicalBasis` and `Syscall/PPMContract` are built only through the Textbook
audit (second command, also part of `FormalRV.Targets.All`), and `Parametric/Render`, imported by
`scripts/emitters/print_qec_program.lean`, is outside every target
([outside_targets.txt](../../docs/codemap/outside_targets.txt)). The BB18 declaration is checked from
`compiler/` by `dune exec test/qppm_to_qec/merged_code_tests.exe`.
