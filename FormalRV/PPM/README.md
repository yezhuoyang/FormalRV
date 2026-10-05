# FormalRV/PPM: Pauli-product-measurement foundations

Ground definitions for computation by Pauli-product measurements: Pauli algebra, a small PPM
program IR with outcome-conditioned Pauli-frame corrections, its stabilizer (Gottesman) and
state-vector semantics, Clifford and magic-state rules, and Gidney's measurement-based AND. The
`.qppm` language is not here: it is `FormalRV/QParamPPM`, with specs in `FormalRV/QParamSpecPPM`.
Those layers, the compiler pass proofs in `FormalRV/Compile` and the arithmetic adders reuse
the modules below.

17 of the 18 modules are in the default build, reached through their importers; there is no
aggregator file. For current importers run `python scripts/codemap/codemap.py area FormalRV/PPM`.

## Subfolders

`Syntax/`
- `Program.lean`: the PPM program IR (`PPMStmt`, `PPMProg`): outcome-binding measurements and
  explicit frame corrections. No imports. Importers include `FormalRV/QParamPPM/Ast.lean` and
  `FormalRV/Resource/PPMCount.lean`.
- `PauliAlgebra.lean`: phase-free product of sparse Pauli products (the frame algebra, `mulF`).
- `Core.lean`: Pauli operators, `PauliString`, commutation, and the [[4,2,2]] schedule objects.
- `PauliSemantics.lean`: decidable Pauli algebra with phases.

`Semantics/`
- `ProgramSemantics.lean`: the executor `run` for `PPMProg`, by reuse of the Gottesman update;
  `run_outs_length`, `run_magicT` and `run_magicCCZ` tie the resource counters to every trace.
- `PPMOperational.lean`: the Gottesman update `apply_PPM_pos` / `apply_PPM_neg`.
- `PPMSemanticsGeneral.lean`: parametric measurement laws for that update.
- `PPMDenote.lean`: state-vector denotation: Pauli projectors and measure-and-correct gadgets.
- `LogicalState.lean`: matrix model of Paulis and the two-patch [[4,2,2]] state.
- `SelectedMeasurement.lean`: the record-selected Pauli product of `.qppm` / `.qec`
  (`Z q[b]^m[k]`) over the ground executor. Not imported by anything, so not in any build target.

`Rules/`
- `CliffordConj.lean`: gate-level Clifford conjugation of a stabilizer measurement.
- `CliffordPPMRules.lean`: Clifford gates realized by Pauli measurements with back-action.
- `PPMUpdateInvariants.lean`: parametric invariants of the Gottesman update.
- `EightTToCCZScheme.lean`: the 8T to CCZ identity.
- `ZXStabilizer.lean`: ZX calculus for lattice surgery, related to the PPM layer.

`Magic/`
- `MagicStateTeleport.lean`: T gate by magic-state teleportation, proved on state vectors.
- `GidneyAND.lean`: Gidney's measurement-based AND. The reverse T-count of 0 is arithmetic
  only; there is no measurement-semantics proof of the reverse half.

`Compiler/`
- `StabProgram.lean`: a general Pauli-measurement program IR with outcome-conditional
  back-action and its stabilizer semantics. Imported by `FormalRV/QEC/LatticeSurgery`.

`Compiler/README.md` and `Semantics/README.md` name files that are gone (`Semantics/README.md`
does describe `SelectedMeasurement` correctly). This file is the current map.

## Namespaces

Namespaces are mixed and do not follow the folder: `FormalRV.PPM.Prog` (Program, PauliAlgebra,
ProgramSemantics, SelectedMeasurement), `FormalRV.BQCode` (Core, LogicalState, GidneyAND),
`FormalRV.Framework.*` (PauliSemantics, PPMOperational, PPMSemanticsGeneral, every `Rules/`
module, StabProgram, MagicStateTeleport),
`FormalRV.PPM.Semantics.PPMDenote`. Read the file header before `open`.

There are three Pauli algebras with separate consumers: `Syntax/Core.lean`,
`Syntax/PauliSemantics.lean` and `Syntax/PauliAlgebra.lean`. Unifying them is a proof refactor.

## Where new code goes

- Ground PPM semantics and rewrite laws: `Semantics/` and `Rules/` here.
- The `.qppm` language, readers and specs: `FormalRV/QParamPPM`, `FormalRV/QParamSpecPPM`.
- Proofs about `.prog` to `.qppm` or `.qppm` to `.qec` passes: `FormalRV/Compile`.
- PPM resource counters: `FormalRV/Resource/PPMCount.lean`.

## Layering rules

`scripts/checks/check_layering.py` rule R3 lets `FormalRV/Resource/*.lean` import only
`FormalRV.Core.*`, `FormalRV.Resource.*` and a fixed list of leaf IRs, one of which is
`FormalRV.PPM.Syntax.Program` ("the PPM program leaf IR (zero imports)"). Keep
`Syntax/Program.lean` free of imports.

Design: `docs/design/SELECTIVE_MEASUREMENT_AND_JOINT_SURGERY.md` (for `SelectedMeasurement`).
