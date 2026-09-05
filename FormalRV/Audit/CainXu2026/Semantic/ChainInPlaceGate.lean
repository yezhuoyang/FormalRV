import FormalRV.Audit.CainXu2026.Semantic.ChainInPlace
import FormalRV.Verifier.DepGate

/-!
# `ChainInPlaceGate` — CX-2, GATED

`#verify_clean` says `qclaInPlace_from_chain` is proved.  This file says the thing `#verify_clean`
cannot: that it is proved FROM THE SIX CALLEES' PARSED ROWS — including CX-1's CHAINED twin at
stage 7 — and NOT through the whole-gate route `qclaInPlace_correct` takes.

★★★★★★ **THE DEFECT, AS A FACT OF THE BUILD.**  `#deps_of` reports that the legacy
`qclaInPlace_correct` cites NONE of `cxInitGReq`, `cxInitPReq`, `cxCarryReq`, `cxSumInReq`,
`cxNotBReq`, `cxComputeInvReq` — all six.  Rewrite any of those six `spec` blocks in
`80_CainXu2026.prog` and the legacy theorem still goes through; `qclaInPlace_from_chain` does not.

⚠ `carryGate_action` and `carryInv_cancels` are CITED and must be: they are inside the leaves
`qclaCarry_correct` / `qclaCarryInv_correct`, and `qclaCarryInv_correct` is inside CX-1's twin.
⚠ `computeInvGate_wellTyped` and `carryGate_wellTyped` are CITED and must be: they are the
STRUCTURAL inputs `IsPairChannel.gateCom` demands, not semantic bypasses.  What IS forbidden is
`inPlaceGate_wellTyped` / `inPlaceGate_local` (this chain builds the eight `hpair`s per stage) and
the whole-gate facts `inPlaceGate_action` / `computeInv_cancels` / `computeGate_action`.

The lists were found with `#deps_of` and then pinned — do not shorten them.  Every negative is in
scope (`QclaCarry` is transitively imported), so a renamed legacy theorem cannot make it silently
vacuous.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.CainXu2026.Semantic.ChainInPlaceGate`
-/

/-! ## §1  CX-2 — `qclaInPlace` from its eight statements' parsed rows -/

#chain_gate FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain
  cites [
    -- the seven parsed blocks the chain reads (change any `.prog` text ==> these change)
    FormalRV.Audit.CainXu2026.SemanticProof.cxInPlaceReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitPReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxCarryReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxComputeInvReq,
    -- the five leaf rows, as rows
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitG_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInitP_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaCarry_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaSumIn_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaNotB_correct,
    -- ⭐ stage 7 is CX-1's CHAINED twin, never the legacy `qclaComputeInv_correct`
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct_via_chain,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_from_chain,
    -- the two windows that let bands ride
    FormalRV.Audit.CainXu2026.SemanticProof.carryGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInvGate_local,
    -- the composition rules the links go through
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofRow,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.QParamSpec.CallFrame.WindowLocal.mono,
    -- the bridge between the two shapes a lowered `for` is written in
    FormalRV.QParamSpec.CallFrame.gateCom_ccxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_cxLevel_eq_foldl,
    FormalRV.QParamSpec.CallFrame.gateCom_xLevel_eq_foldl,
    -- the two arithmetic joins CX-2 spends
    FormalRV.QParamSpec.BasisCarryTree.cPG_eq_carryAtB_below,
    FormalRV.QParamSpec.BasisCarryTree.carryAtB_congr_of_compl_sum]
  avoids [
    -- the legacy whole-gate route and everything it reads its answer off
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_lower,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_action,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_local,
    FormalRV.Audit.CainXu2026.SemanticProof.inPlaceGate_wellTyped,
    -- and CX-1's legacy row, which stage 7 must NOT reach
    FormalRV.Audit.CainXu2026.SemanticProof.qclaComputeInv_correct,
    FormalRV.Audit.CainXu2026.SemanticProof.computeInv_cancels,
    FormalRV.Audit.CainXu2026.SemanticProof.computeGate_action,
    sorryAx]

/-! ## §2  the gate is not vacuous

⚠ `carryGate_action` IS cited — it sits inside `qclaCarry_correct`, a LEAF row of this chain.
Forbidding it would be wrong, and the self-test below records that the gate can tell the
difference: asked to avoid it, the gate REJECTS. -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_from_chain
  cites []
  avoids [FormalRV.Audit.CainXu2026.SemanticProof.carryGate_action]

/-! ★★★★★★ **AND HERE IS THE DEFECT ITSELF, AS A FACT OF THE BUILD.**  The legacy
`qclaInPlace_correct` does NOT rest on ANY of its six callees' spec blocks — asked to cite three of
them, the gate REJECTS.  (`#deps_of` reports all six absent from its 18 438-constant closure.) -/

#chain_gate_rejects FormalRV.Audit.CainXu2026.SemanticProof.qclaInPlace_correct
  cites [
    FormalRV.Audit.CainXu2026.SemanticProof.cxSumInReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxNotBReq,
    FormalRV.Audit.CainXu2026.SemanticProof.cxInitGReq]
  avoids []
