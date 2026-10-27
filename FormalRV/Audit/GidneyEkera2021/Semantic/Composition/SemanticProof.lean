import Lean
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
-- the SPEC-SIDE half of the `unaryQROMSegCoh` transport, discharged: `Lookup.prog`'s proved
--   row carries to `GE2021.prog`'s block on the SAME circuit, through the rename / field /
--   `DefEnv` congruences.  Imported HERE because the lakefile has no glob — an unimported module
--   is never compiled (`unreachable-lean-files-are-never-compiled`).
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.SegCohTransport
-- 2026-09-04 — the three rows for the spec holes filled in `GE2021.prog`.
--   `powerProductRelease` and `ge2021UnlookPhaseup` are MEASURING blocks (their `cb` guards are
--   what makes them true); `gIdealIQFTRead` is the per-stage windowed inverse QFT.
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProductRelease
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead
-- `gIdealIQFT`'s row is PROVED but is NOT a chain link: `Assertion.toVec` pins every wire the
--   callee's `assumes` does not name to `|0⟩`, and mid-loop those wires hold the untransformed
--   high bits of `e`.  The gate file RECORDS that gap with two `#chain_gate_rejects` lines.
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
-- THE FIRST CHAIN LINK ACROSS MEASUREMENT-BASED UNCOMPUTATION.
--   `ge2021Unlookup` FROM its five callee rows: powerProduct x2 (unitary), ge2021UnlookPhaseup
--   and powerProductRelease x2 (all three MEASURE).  No `CellStep` rule can touch a measuring
--   callee -- each needs `IsPairChannel`, and a `Com.meas` gives a MIXTURE -- so this goes
--   through `MxStep`/`specTriple_meets_mx` (`QParamSpec/SpecTripleMeasFrame.lean`).
import FormalRV.Audit.GidneyEkera2021.Semantic.Lookup.ChainUnlookup

/-!
# The GE2021 assumes/ensures column, gathered

This module declares nothing; importing it brings in the per-topic modules of GE2021's semantic column,
most of which declare into the namespace `FormalRV.Audit.GidneyEkera2021.SemanticProof`. They are the
source bindings (`Bindings`); the rows and lowerings of `copyWindowTo`, `holdCtrl` and `hadamards`,
`readout` and `gExpAllMeasure`, `powerProduct`, `relocAdder`, `cosetPrepFromZero` and
`maskedPhaseFlips`, with the shared runway-add basis; the `unaryQROMSegCoh` transport
(`SegCohTransport`); the measuring blocks `powerProductRelease` and `ge2021UnlookPhaseup` and the
windowed inverse QFT read; the `gIdealIQFT` chain (`ChainIdealIQFT`); and the unlookup chain across
measurement-based uncomputation (`ChainUnlookup`).
-/

-- …and its gate: the first chain link across measurement-based uncomputation, asked
--   whether it really rests on its five callee rows.

-- reparse-2026-08-29
