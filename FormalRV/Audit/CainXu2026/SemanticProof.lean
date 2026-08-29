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

-- reparse-2026-08-29
