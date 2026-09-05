import FormalRV.Audit.CainXu2026.Semantic.ChainPiece
import FormalRV.Verifier.DepGate

/-!
# `ChainPieceGate` — CX-3, GATED

`qclaPieceAddC_from_chain` rests on the `qclaInPlace` ROW; `qclaPieceAddC_correct` does not.  This
file says both, mechanically.

⚠ `inPlaceGate_action` is CITED and must be: it is the content of `qclaInPlace_correct`, which is
this chain's LEAF.  What the chain must avoid is the LEGACY ROW that re-derives the adder's action
without ever reading `qclaInPlace`'s `ensures` text.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainPieceGate`
-/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_from_chain
  cites [
    -- the two parsed blocks (change either `.prog` text ==> this changes)
    FormalRV.Audit.CainXu2026.SemanticProof.cxPieceAddCReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    -- ⭐ the callee's row is CX-2's CHAINED twin, never the legacy `qclaInPlace_correct`.
    -- That one swap is what carries this gate down past `qclaInPlace` to ITS six callees.
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain,
    -- ...and CX-1's twin under that
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    -- the six blocks BELOW the callee, now inside this closure: edit ANY of their
    -- `spec { … }` text in `80_CainXu2026.prog` and CX-3 breaks
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- its window, and the two composition rules
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn]
  avoids [
    FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct,
    -- ⭐ the legacy LEAF is no longer reached either: since CX-3 took CX-2's twin, the
    -- whole-gate route `qclaInPlace_correct` / `inPlaceGate_action` left the closure.
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_action,
    sorryAx]

/-! ★★★★★★ **THE DEFECT, AGAIN AS A FACT OF THE BUILD.**  The legacy `qclaPieceAddC_correct` does
not rest on the `qclaInPlace` spec block: asked to cite `cxInPlaceReq`, the gate REJECTS.  Rewrite
`qclaInPlace`'s `ensures` in the artifact and the legacy theorem still goes through;
`qclaPieceAddC_from_chain` does not. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaPieceAddC_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq]
  avoids []
