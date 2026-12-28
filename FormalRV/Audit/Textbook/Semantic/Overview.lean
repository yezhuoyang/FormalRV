-- Direct imports of all ten modules (detachment-proof): `RowClose` alone would
-- already pull in eight of them, but naming each one keeps a future edit to
-- `RowClose`'s import list from silently dropping a module out of the build.
import FormalRV.Audit.Textbook.Semantic.Composition.Proof
import FormalRV.Audit.Textbook.Semantic.Composition.WorkBandLinearity
import FormalRV.Audit.Textbook.Semantic.Composition.ControlLift
import FormalRV.Audit.Textbook.Semantic.Composition.ControlMatrixLift
import FormalRV.Audit.Textbook.Semantic.Composition.EmbedOuterRelabel
import FormalRV.Audit.Textbook.Semantic.Composition.SlEmbedClosure
import FormalRV.Audit.Textbook.Semantic.Composition.ModexpInduction
import FormalRV.Audit.Textbook.Semantic.Composition.ProgramRow
import FormalRV.Audit.Textbook.Semantic.Composition.RowClose
-- the row's precondition, decoded from the parsed `requires` rather than restated in ℕ
import FormalRV.Audit.Textbook.Semantic.Contracts.RequiresDecode
-- the orbit route to the `outcomes` column — coefficient-level, so it does not touch (G2-1)
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesOrbit
-- the joint: `eventProb`'s filtered sum = `shor_bound_of_peak`'s weighted sum
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesClose
import FormalRV.Audit.Textbook.Semantic.Composition.CtrlDescend
-- the parsed `outcomes` row with every hypothesis discharged, at every modulus
import FormalRV.Audit.Textbook.Semantic.Readout.Outcomes.OutcomesRow

/-!
# Textbook Shor semantic audit: module overview

This module is the entry point of the textbook Shor reference lane: the plain order-finding circuit
of `Shor.prog`, carried end to end so that the layer stack (QParam → QParamPPM → QParamQEC →
QParamSys) has one example against which the paper lanes (`Gidney2025`, `GidneyEkera2021`,
`CainXu2026`) can be read. It declares nothing; it imports every module of the lane directly, so
that an edit to one module's import list cannot silently drop another from the build.
`FormalRV.Targets.Textbook` imports it.

## Contents

- `Proof`: parse bindings (`prog_env`, `qparmspec_def`) of `Shor.prog` (25 gadgets, 26 spec blocks)
  and the gadget-level rows and `toGate?` tower.
- `WorkBandLinearity`: the work-band split the `shor` row is stated over.
- `ControlLift` and `ControlMatrixLift`: control lifting, and its matrix twin.
- `EmbedOuterRelabel` and `SlEmbedClosure`: the `@ shift(off)` outer-relabel transport and the
  straight-line fragment closed under `.embed`.
- `ModexpInduction`: the modular-exponentiation induction.
- `ProgramRow` and `RowClose`: the `shor` program row, reduced to one goal and closed
  (`shor_correct`).
- `RequiresDecode`: the row's precondition decoded from the parsed `requires`.
- `OutcomesOrbit`, `OutcomesClose` and `OutcomesRow`: the `outcomes` column.
- `CtrlDescend`: the `Circ`-level control-removal pre-pass toward the PPM lane.

## Namespaces

The declarations live under `FormalRV.QParamSpec.CorpusShor` (`Proof`) or
`FormalRV.QParamSpec.CorpusShorRow.*` (the row modules); `CtrlDescend` uses
`FormalRV.Audit.Vanilla.CtrlDescend`. The module path and the namespace therefore differ; search by
namespace, not by folder.
-/
