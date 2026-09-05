import FormalRV.Audit.CainXu2026.Semantic.ChainRunway
import FormalRV.Verifier.DepGate

/-!
# `ChainRunwayGate` — CX-4, GATED

`#verify_clean` says `qclaRunwayAddC_from_chain` is proved.  This file says the thing
`#verify_clean` cannot: that it is proved FROM CX-3's CHAINED `qclaPieceAddC` ROW, and NOT through
the whole-loop route `qclaRunwayAddC_correct` takes.

The legacy row collapses the loop to its `p`-th trip — every OTHER trip runs on an all-zero block
where the adder is the identity (`inPlaceGate_id_on_zero`), and `ascGate_only_trip` reads the
answer off the surviving trip's circuit.  `#deps_of` on it reports

    ✗ avoids cxPieceAddCReq   ✗ avoids cxInPlaceReq   ✗ avoids qclaPieceAddC_correct

— it rests on NO callee spec block at all.  §2 records that as a build fact.

⚠ UPDATED once CX-2 landed.  This file used to cite `qclaInPlace_correct` as the chain's leaf,
because CX-3 took its callee row from the legacy theorem.  `ChainPiece` now takes CX-2's twin
`qclaInPlace_correct_via_chain`, so the whole-gate route (`qclaInPlace_correct`,
`inPlaceGate_action`) has LEFT the closure and the ladder reaches four levels down, to
`qclaInitG` / `qclaInitP` / `qclaCarry` / `qclaSumIn` / `qclaNotB` / `qclaComputeInv` and
CX-1's three below that.  The leaf of this chain is now those six parsed rows, not one gate.

The lists were found with `#deps_of` and then pinned — do not shorten them.  Every negative must be
in scope, so a renamed legacy theorem cannot make it silently vacuous; `ChainRunway` already
imports `QclaRunway` (which brings `qclaRunwayAddC_correct` and `inPlaceGate_id_on_zero`) and
`Rail` (which brings `ascGate_only_trip`).  Do not trim the imports.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainRunwayGate`
-/

/-! ## §1  CX-4 — `qclaRunwayAddC` from the chained `qclaPieceAddC` row -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_from_chain
  cites [
    -- the parsed blocks the chain reads (change any `.prog` text ==> these change)
    FormalRV.Audit.CainXu2026.SemanticProof.cxRunwayAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    -- CX-3, as the link — the CHAINED twin, not the legacy row
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_from_chain,
    -- the rows under it — CX-2's twin, and CX-1's under that.  NOT the legacy leaf.
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    -- ...and the deeper parsed blocks the ladder now reaches, four levels down
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- the window each trip is local to
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    -- the runway's block arithmetic — cross-piece disjointness and the piece count
    FormalRV.Audit.CainXu2026.SemanticProof.block_disjoint,
    FormalRV.Audit.CainXu2026.SemanticProof.block_fits,
    FormalRV.Audit.CainXu2026.SemanticProof.cx_pieceCount_value,
    -- the composition rules the link goes through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.ofFrame,
    FormalRV.QParamSpec.CallFrame.CellStep.range,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.QParamSpec.CallFrame.WindowLocal.mono,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_ascGate_eq_foldl]
  avoids [
    -- the legacy whole-loop route, and the two facts it reads its answer off
    FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_id_on_zero,
    -- and the legacy leaf, which CX-3's switch to CX-2's twin removed from the closure
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.QParamSpec.BasisRail.ascGate_only_trip,
    sorryAx]

/-! ## §2  the defect itself, as a fact of the build

★★★★★★ The legacy `qclaRunwayAddC_correct` does not rest on the `qclaPieceAddC` spec block:
asked to cite `cxPieceAddCReq`, the gate REJECTS.  Rewrite `qclaPieceAddC`'s `ensures` in the
artifact and the legacy theorem still goes through; `qclaRunwayAddC_from_chain` does not. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaRunwayAddC_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq]
  avoids []
