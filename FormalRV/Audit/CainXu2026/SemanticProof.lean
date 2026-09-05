/-
  FormalRV.Audit.CainXu2026.SemanticProof — ★★★★★ **CAIN–XU's `assumes`/`ensures` COLUMN.**

  ⚠ THIS FILE IS A TABLE OF CONTENTS.  It was a single 4,032-line module; the rows now live under
  `Semantic/`, and this module re-exports them so every existing consumer keeps working.  The
  NAMESPACE is unchanged, so no theorem was renamed.

  ★ THE PARTS FORM A CHAIN, each importing the one before it, and that is deliberate: a single
  Lean file is already topologically sorted, so a linear chain reproduces the original reading
  order EXACTLY and cannot introduce a cycle or a forward reference.  A finer DAG is possible and
  is not worth the risk of getting the dependency edges wrong by hand.

    Semantic.Bindings    the artifact, bound
    Semantic.Cuccaro     `cuccaroMAJ`, `cuccaroUMA`
    Semantic.QclaBands   `qclaNotB`, `qclaInitP`, `qclaSumOut`, `qclaSumIn`
    Semantic.Prep        `cPrepConst`, `cPrepMasked`
    Semantic.QclaCcx     `qclaInitG`, `qclaMask`
    Semantic.Fanout      `qclaFanout`, `qclaFanoutInv`
    Semantic.RelocAdder  `relocAdder`
    Semantic.SmallRows   `hadamards`, `cxExpMeasure`
    Semantic.CosetPrep   `cosetPrepFromZero` — the lane's FIRST Σ row; shared with GE2021, which
                         declares the same block (its offset is `k`, not `kOff`)
    Semantic.MulConst    `mulInPlaceConst`, `mulFromLowConst` — the ALGORITHM is SHARED, in
                         `QParamSpec.Corpus.MulConstBasis`: `60_GE2021.prog` declares the same two
                         blocks with the same spec over the same 13 gadgets
    Semantic.QclaPiece   `qclaPieceAdd` — the INTERLEAVED runway piece (`st = 2`, `x` on the odd
                         offsets and `y` on the even ones).  ⚠ NOT a relabelling of the Std row:
                         the writer names its bands in the OPPOSITE order and MERGES the two
                         ancilla bands into one range, so `basisOf` nests differently — equal
                         only because the bands are disjoint, which is a `funext`, not a `rfl`.
    Semantic.QclaStd     `qclaInPlaceStd` / `qclaOutOfPlaceStd` — the CONTIGUOUS-layout wrappers.
                         ★ No circuit and no arithmetic: one call at `st = 1`, so `QclaCarry`'s
                         action lemmas apply verbatim.  ⚠ What is NOT free is the BAND SHAPE —
                         these write RANGES where the general blocks write STRIDED bands, which
                         are different `Writer`s, so each needs its own driver application.
    Semantic.QclaCarry   `qclaCarry` and `qclaCarryInv` — Draper's carry-lookahead tree, both
                         directions.  ⭐ They gated the lane's other TWELVE open rows, which are all composites over it and
                         `qclaCarryInv`.  The (p,g) monoid is `QParamSpec.Corpus.CarryTreeBasis`
                         and the level fold is `QParamSpec.Corpus.CcxLevelBasis`, both shared

  ⚠ EACH PART BINDS THE `.prog` ITSELF.  `scripts/survey_basis_rows.py` scans only Lean files that
  bind it, so a row in a file with no `qparmspec_def` would be PROVED AND UNCOUNTED.

  `resource` is `ResourceProof.lean`; `outcomes` is nobody's yet.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.CosetPrep
import FormalRV.Audit.CainXu2026.Semantic.QclaCarry
import FormalRV.Audit.CainXu2026.Semantic.QclaStd
import FormalRV.Audit.CainXu2026.Semantic.QclaPiece
import FormalRV.Audit.CainXu2026.Semantic.QclaCtrl
import FormalRV.Audit.CainXu2026.Semantic.QclaRunway
-- the carry tree's WINDOW (`gIn` at each level family): what lets a caller's fourth band ride
import FormalRV.Audit.CainXu2026.Semantic.QclaLocality
-- CX-1: `qclaComputeInv` PROVED FROM the `qclaCarryInv`/`qclaInitP`/`qclaInitG` PARSED ROWS
import FormalRV.Audit.CainXu2026.Semantic.ChainQcla
-- ...and the DEPENDENCY claim: CX-1 rests on the three parsed rows and NOT on the whole-gate
-- route.  Its second self-test records the defect: the legacy row does not cite `cxInitGReq`.
import FormalRV.Audit.CainXu2026.Semantic.ChainQclaGate
-- CX-3: `qclaPieceAddC` PROVED FROM the `qclaInPlace` PARSED ROW, and gated the same way.
-- CX-2: `qclaInPlace` PROVED FROM its SIX callees' parsed rows (8 statements, `CellStep.seq` x7).
-- Stage 7 cites CX-1's CHAINED twin, so the legacy `computeInv_cancels` route is never reached.
import FormalRV.Audit.CainXu2026.Semantic.ChainInPlace
-- ...and the DEPENDENCY claim for CX-2, with TWO self-tests: the legacy `qclaInPlace_correct`
-- cites NONE of its six callees' blocks, and the gate is non-vacuous (`carryGate_action`).
import FormalRV.Audit.CainXu2026.Semantic.ChainInPlaceGate
-- CX-3: `qclaPieceAddC` PROVED FROM the `qclaInPlace` PARSED ROW, and gated the same way.
-- Its callee row is CX-2's twin, which is what makes this ladder chained four levels deep.
import FormalRV.Audit.CainXu2026.Semantic.ChainPiece
import FormalRV.Audit.CainXu2026.Semantic.ChainPieceGate
-- CX-4: `qclaRunwayAddC` PROVED FROM the `qclaPieceAddC` row, over the piece loop
-- (`CellStep.range` + `CellStep.ofFrame` for the off-trips + `CellStep.ofRow` at trip p).
import FormalRV.Audit.CainXu2026.Semantic.ChainRunway
import FormalRV.Audit.CainXu2026.Semantic.ChainRunwayGate
-- ★ the four `_correct_via_chain` TWINS, gated.  Their `_from_chain` partners were already
--   gated; the TWIN is what a caller actually cites, so an ungated twin is the hole a
--   caller falls through.
import FormalRV.Audit.CainXu2026.Semantic.ChainTwinsGate

-- reparse-2026-08-29
