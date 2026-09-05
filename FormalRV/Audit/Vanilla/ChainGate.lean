import FormalRV.Audit.Vanilla.ChainOutcomes
import FormalRV.Verifier.DepGate

/-!
# `ChainGate` — THE VANILLA CHAIN, GATED

★★★★★★ `#verify_clean` says the two top theorems are proved.  This file says something
`#verify_clean` cannot: that they are proved FROM THE PARSED ROWS, THROUGH THE CHAIN, and NOT
through the legacy per-row proofs that bypass it.

    #chain_gate <top> cites [parsed blocks, every `_via_chain` link, every leaf row]
                      avoids [every legacy theorem that proved the same statement WITHOUT the rows]

If a future edit re-routes `shor_correct_via_chain` through `modmult_MCP_gate_apply_encode`
(the arithmetic-layer equation the legacy `shor_correct` used), or drops the citation of
`shAdderReq`, THIS FILE FAILS TO BUILD.  That is the mechanical meaning of "if any gadget spec is
wrong, the final theorem breaks": a wrong `.prog` text changes the parsed block, the parsed
block is in the closure, and the closure is what the theorem type-checks against.

The two gates are the FINAL STEP of the canonical recipe (`CHAIN_METHOD.md` §5).  Each link file
(`ChainAdder` … `ChainOutcomes`) carries its own `#verify_clean` lines; the dependency question
is asked ONCE, here, at the top, because the closure of the top contains every link.

The lists were FOUND with `#deps_of` and then PINNED — do not shorten them.  Every negative must
be in scope (the gate resolves every name), so a renamed legacy theorem cannot make a negative
silently vacuous.
-/

/-! ## §1  `shor_correct_via_chain` — the program's state row (link 7) -/

#chain_gate FormalRV.QParamSpec.CorpusShorRow.Chain.shor_correct_via_chain
  cites [
    -- the parsed blocks the chain reads (change the `.prog` text ⇒ these change)
    FormalRV.QParamSpec.CorpusShor.shShorReq,
    FormalRV.QParamSpec.CorpusShor.shModMulMCPReq,
    FormalRV.QParamSpec.CorpusShor.shModMulInPlaceReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    -- the eight links, top to bottom
    FormalRV.QParamSpec.CorpusShorRow.Chain.mcpGateAction_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_gate,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    -- the leaves (basis-rail rows of the gadgets with no callee)
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    FormalRV.QParamSpec.CorpusShor.encodeAdapter_correct,
    -- the composition rule the links go through
    FormalRV.QParamSpec.CallFrame.specTriple_meets]
  avoids [
    -- the legacy modexp induction and its arithmetic-layer step
    FormalRV.QParamSpec.CorpusShorRow.Modexp.trip_mcpState,
    FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_mcpState,
    FormalRV.QParamSpec.CorpusShorRow.Modexp.shor_hR2,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shorWorkClean_proved,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shor_correct,
    -- the legacy per-row proofs of the SAME rows (proved from circuits, not from callees)
    FormalRV.QParamSpec.CorpusShor.modMulMCP_correct,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct,
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_channel,
    -- the arithmetic-layer equations that bypass every row
    FormalRV.BQAlgo.modmult_MCP_gate_apply_encode,
    FormalRV.BQAlgo.modmult_inplace_candidate_state_eq,
    sorryAx]

/-! ## §2  `vanillaShor_outcomes_via_chain_at_blockCtx` — the program's `outcomes` row (link 8) -/

#chain_gate FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.vanillaShor_outcomes_via_chain_at_blockCtx
  cites [
    -- the parsed blocks
    FormalRV.QParamSpec.CorpusShor.shShorReq,
    FormalRV.QParamSpec.CorpusShor.shModMulMCPReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    -- the parsed `outcomes` text, decoded — not restated
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.sh_outcomes_pin,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.shPred,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.shBound,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.rFound_is_r_found,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.shAnt_decode,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.shorGrounding_at_blockCtx,
    FormalRV.QParamSpec.CorpusShorRow.ReqDecode.shor_blockCtx_recBase,
    -- the chained modexp (link 7) and everything under it
    FormalRV.QParamSpec.CorpusShorRow.Chain.modexpLoop_mcpState_via_chain,
    FormalRV.QParamSpec.CorpusShorRow.Chain.mcpGateAction_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_gate,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    FormalRV.QParamSpec.CorpusShor.encodeAdapter_correct,
    -- the lowering shape (the program's circuit IS the four calls) and the measurement analysis
    FormalRV.QParamSpec.CorpusShorRow.shProgC,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shProgC_elab_split,
    FormalRV.QParamSpec.CorpusShorRow.ChainOutcomes.qftInv_call_lowers,
    FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit.shorBandRead_eq_avg_qpe_prob]
  avoids [
    FormalRV.QParamSpec.CorpusShorRow.Modexp.modexpLoop_mcpState,
    FormalRV.QParamSpec.CorpusShorRow.Modexp.trip_mcpState,
    FormalRV.QParamSpec.CorpusShorRow.Modexp.shorLoop_carries_the_nparH_superposition,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shorLoop_at_the_real_cells,
    FormalRV.QParamSpec.CorpusShorRow.WireA.nparH_then_loop,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shor_correct,
    FormalRV.QParamSpec.CorpusShorRow.WireA.shorWorkClean_proved,
    -- the legacy `outcomes` route, which left `hbound`/`hw`/`hterm` open
    FormalRV.QParamSpec.CorpusShorRow.OutcomesClose.vanillaShor_outcomes_closed,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_correct,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct,
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_channel,
    FormalRV.BQAlgo.modmult_MCP_gate_apply_encode,
    FormalRV.BQAlgo.modmult_inplace_candidate_state_eq,
    sorryAx]
