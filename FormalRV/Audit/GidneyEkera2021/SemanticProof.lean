/-
  FormalRV.Audit.GidneyEkera2021.SemanticProof — ★★★★★ **GE2021's `assumes`/`ensures` COLUMN.**

  ⚠ THIS FILE IS A TABLE OF CONTENTS.  It was a single 1,753-line module; the rows now live one
  per topic under `Semantic/`, and this module re-exports them so every existing consumer of
  `FormalRV.Audit.GidneyEkera2021.SemanticProof` keeps working unchanged.  The NAMESPACE is
  unchanged too, so no theorem was renamed.

    Semantic.Bindings      the artifact, bound — `prog_env`, `qparmspec_defs`, the census pin
    Semantic.CopyWindow    `copyWindowTo`
    Semantic.SmallRows     `holdCtrl`, `hadamards`
    Semantic.Readout       `readout`, `gExpAllMeasure`   (both MEASURING rows)
    Semantic.PowerProduct  `powerProduct` — model, value chain, act, 2-D induction, lowering
    Semantic.RelocAdder    `relocAdder`'s lowering at `geGadgets` — SEVEN `rfl`s, nothing else;
                           the machinery is `QParamSpec.Corpus.RelocAdderBasis`, shared with
                           `80_CainXu2026.prog` whose text for these five gadgets is identical
    Semantic.CosetPrep     `cosetPrepFromZero` — the lane's FIRST Σ row; shared with CainXu, which
                           declares the same block (its offset is `kOff`, not `k`)
    Semantic.MulConst      `mulInPlaceConst`, `mulFromLowConst` — the algorithm AND the row driver
                           are `QParamSpec.Corpus.MulConstBasis`, shared with CainXu, which
                           declares the same two blocks with the same spec
    Semantic.RunwayAdd     `gRunwayAdd`  — the piece loop; its layout/frame/fold are SHARED, in
                           `QParamSpec.Corpus.RunwayAddBasis`, because `80_CainXu2026.prog`'s
                           `qclaRunwayAddC` has the same layout with a different piece adder
    Semantic.MaskedPhaseFlips  `maskedPhaseFlips` — the lane's first SIGN row; the CZ grid
                           itself is `QParamSpec.Corpus.CZBasis`, over the generic
                           ascending product `QParamSpec.Corpus.AscProductBasis`

  ⚠ EACH PART BINDS THE `.prog` ITSELF.  `scripts/survey_basis_rows.py` scans only Lean files that
  bind it, so a row in a file with no `qparmspec_def` would be PROVED AND UNCOUNTED.

  `resource` is `ResourceProof.lean`; `outcomes` is nobody's yet.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.CopyWindow
import FormalRV.Audit.GidneyEkera2021.Semantic.SmallRows
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Semantic.RelocAdder
import FormalRV.Audit.GidneyEkera2021.Semantic.CosetPrep
import FormalRV.Audit.GidneyEkera2021.Semantic.RunwayAdd
import FormalRV.Audit.GidneyEkera2021.Semantic.MaskedPhaseFlips
import FormalRV.Audit.GidneyEkera2021.Semantic.SegCohShared
-- ★ the SPEC-SIDE half of the `unaryQROMSegCoh` transport, discharged: `40_Lookup.prog`'s proved
--   row carries to `60_GE2021.prog`'s block on the SAME circuit, through the rename / field /
--   `DefEnv` congruences.  ⚠ Imported HERE because the lakefile has no glob — an unimported module
--   is never compiled (`unreachable-lean-files-are-never-compiled`).
import FormalRV.Audit.GidneyEkera2021.Semantic.SegCohTransport

-- reparse-2026-08-29
