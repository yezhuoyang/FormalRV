import Lean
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
                           `CainXu2026.prog` whose text for these five gadgets is identical
    Semantic.CosetPrep     `cosetPrepFromZero` — the lane's FIRST Σ row; shared with CainXu, which
                           declares the same block (its offset is `kOff`, not `k`)
    Semantic.MulConst      `mulInPlaceConst`, `mulFromLowConst` — the algorithm AND the row driver
                           are `QParamSpec.Corpus.MulConstBasis`, shared with CainXu, which
                           declares the same two blocks with the same spec
    Semantic.RunwayAdd     `gRunwayAdd`  — the piece loop; its layout/frame/fold are SHARED, in
                           `QParamSpec.Corpus.RunwayAddBasis`, because `CainXu2026.prog`'s
                           `qclaRunwayAddC` has the same layout with a different piece adder
    Semantic.MaskedPhaseFlips  `maskedPhaseFlips` — the lane's first SIGN row; the CZ grid
                           itself is `QParamSpec.Corpus.CZBasis`, over the generic
                           ascending product `QParamSpec.Corpus.AscProductBasis`

  ⚠ EACH PART BINDS THE `.prog` ITSELF.  `scripts/surveys/survey_basis_rows.py` scans only Lean files that
  bind it, so a row in a file with no `qparmspec_def` would be PROVED AND UNCOUNTED.

  `resource` is `ResourceProof.lean`; `outcomes` is nobody's yet.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.Bindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CopyWindow
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Contracts.SmallRows
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Outcomes.Readout
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.Adders.RelocAdder
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.CosetPrep
import FormalRV.QParamSpec.Basis.Arithmetic.RunwayAddBasis
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.MaskedPhaseFlips
import FormalRV.Examples.Lookup.Proof
-- ★ the SPEC-SIDE half of the `unaryQROMSegCoh` transport, discharged: `Lookup.prog`'s proved
--   row carries to `GE2021.prog`'s block on the SAME circuit, through the rename / field /
--   `DefEnv` congruences.  ⚠ Imported HERE because the lakefile has no glob — an unimported module
--   is never compiled (`unreachable-lean-files-are-never-compiled`).
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
-- ★ 2026-09-04 — the three rows for the spec holes filled in `GE2021.prog`.
--   `powerProductRelease` and `ge2021UnlookPhaseup` are MEASURING blocks (their `cb` guards are
--   what makes them true); `gIdealIQFTRead` is the per-stage windowed inverse QFT.
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
-- ⚠ `gIdealIQFT`'s row is PROVED but is NOT a chain link: `Assertion.toVec` pins every wire the
--   callee's `assumes` does not name to `|0⟩`, and mid-loop those wires hold the untransformed
--   high bits of `e`.  The gate file RECORDS that gap with two `#chain_gate_rejects` lines.
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
-- ★★★★★★ THE FIRST CHAIN LINK ACROSS MEASUREMENT-BASED UNCOMPUTATION.
--   `ge2021Unlookup` FROM its five callee rows: powerProduct x2 (unitary), ge2021UnlookPhaseup
--   and powerProductRelease x2 (all three MEASURE).  No `CellStep` rule can touch a measuring
--   callee -- each needs `IsPairChannel`, and a `Com.meas` gives a MIXTURE -- so this goes
--   through `MxStep`/`specTriple_meets_mx` (`QParamSpec/SpecTripleMeasFrame.lean`).
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup
-- ★ …and its gate: the first chain link across measurement-based uncomputation, asked
--   whether it really rests on its five callee rows.

-- reparse-2026-08-29
