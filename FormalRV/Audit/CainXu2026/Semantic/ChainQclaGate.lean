import FormalRV.Audit.CainXu2026.Semantic.ChainQcla
import FormalRV.Verifier.DepGate

/-!
# `ChainQclaGate` — CX-1, GATED

`#verify_clean` says `qclaComputeInv_from_chain` is proved.  This file says the thing
`#verify_clean` cannot: that it is proved FROM THE THREE CALLEES' PARSED ROWS and NOT through the
whole-gate route `qclaComputeInv_correct` takes.

    #chain_gate <top> cites [the parsed blocks, the three leaf rows, the composition rules]
                      avoids [the composite-gate cancellation the legacy proof used]

If a future edit re-routes the chain through `computeInv_cancels` / `computeGate_action` — the
§38/§39 facts about what the WHOLE gate does to one encoded state — or drops the citation of
`cxInitGReq`, THIS FILE FAILS TO BUILD.  That is the mechanical content of "if any gadget spec is
wrong, the row breaks": a wrong `.prog` text changes the parsed block, the parsed block is in the
closure, and the closure is what the theorem type-checks against.

⚠ `carryInv_cancels` is NOT forbidden and must not be: it is inside `qclaCarryInv_correct`, which
is a LEAF row of this chain.  What is forbidden is the COMPOSITE cancellation, which is what would
let the caller's row bypass its callees' specs.

The lists were found with `#deps_of` and then pinned — do not shorten them.  Every negative must be
in scope, so a renamed legacy theorem cannot make it silently vacuous.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainQclaGate`
-/

/-! ## §1  CX-1 — `qclaComputeInv` from the three parsed rows -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain
  cites [
    -- the parsed blocks the chain reads (change the `.prog` text ==> these change)
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryInvReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    -- the three callee rows, as rows
    FormalRV.Audit.CainXu2026.SemanticProof.qclaCarryInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitP_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitG_correct,
    -- the locality that lets the caller's fourth band ride, and the arithmetic join
    FormalRV.Audit.CainXu2026.SemanticProof.carryInvGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.bitWord_cPG_cmp,
    -- the composition rules the links go through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_ccxLevel_eq_foldl]
  avoids [
    -- the legacy whole-gate route: it computes what `carryInv ; cxLevel ; ccxLevel` does to ONE
    -- encoded state and reads the answer off, citing no callee spec at all
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInv_cancels,
    FormalRV.Audit.CainXu2026.SemanticProof.computeGate_action,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_wellTyped,
    sorryAx]

/-! ## §2  the gate is not vacuous

⚠ `carryInv_cancels` IS cited — it sits inside `qclaCarryInv_correct`, a LEAF row of this chain.
Forbidding it would be wrong, and the self-test below records that the gate can tell the
difference: asked to avoid it, the gate REJECTS. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain
  cites []
  avoids [FormalRV.Audit.CainXu2026.SemanticProof.carryInv_cancels]

/-! ★★★★★★ **AND HERE IS THE DEFECT ITSELF, AS A FACT OF THE BUILD.**  The legacy
`qclaComputeInv_correct` does NOT rest on the `qclaInitG` spec at all — asked to cite `cxInitGReq`,
the gate REJECTS.  Rewrite that block's `ensures` in the artifact and the legacy theorem still
goes through; `qclaComputeInv_from_chain` does not.  That is the whole point of this lane. -/
#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct
  cites [FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq]
  avoids []
