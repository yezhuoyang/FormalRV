import FormalRV.Audit.Vanilla.ChainShor
import FormalRV.Verifier.DepGate

/-!
# `ChainLinksGate` — THE EIGHT INTERMEDIATE LINKS OF THE VANILLA LANE, GATED

★★★★★★ `Vanilla/ChainGate.lean` gates the two TOPS of this lane (`shor_correct_via_chain` at
16 cited / 12 avoided, and the `outcomes` row at 25/15).  Nothing gated the LINKS BETWEEN.  This
file does: every `_from_chain` / `_via_chain` theorem from `adder` up to the `modMulMCP` bridge
now carries its own `#chain_gate`, so a re-route at ANY level — not just at the top — fails the
build.

    #chain_gate <link> cites [<every parsed Req below it>, <every callee row>,
                              <the composition rules the link goes through>]
                       avoids [<the legacy theorem that proved the SAME row without the rows>,
                               <every legacy row BELOW it>, sorryAx]

## Why gate the middle at all, when the top is gated?

Because the top gate's `avoids` list names only the legacy theorems the TOP could leak through.
It cannot see a link that quietly swaps its callee's `_via_chain` twin for the callee's legacy
row: the top would still cite every name on its own list, and the ladder would silently stop one
level short.  That is not hypothetical — it is exactly what `CainXu2026/Semantic/ChainRunwayGate`
records happening to CX-3 before CX-2 landed (`qclaInPlace_correct` was the leaf; the twin
replaced it and the ladder gained four levels).  A gate per link is what makes the ladder's DEPTH
build-checked, not just its top.

## The reading of each `avoids` list — load-bearing vs. decoration

Every negative here is load-bearing, and each is load-bearing in one of two ways:

* **the link's OWN legacy counterpart** (`adder_correct` for `adder_from_chain`,
  `condAdd_correct` for `condAdd_from_chain`, …).  Each of these proves the SAME
  `(block, circuit)` obligation by re-running the circuit's arithmetic inside a relabel, citing
  no callee spec at all (§9 pins that as a build fact).  If a link ever became
  `exact <legacy>`, or leaned on it for one branch, the row would stop depending on the callee
  texts and the gate would catch it.
* **the legacy counterpart of a link BELOW it.**  `condAdd_from_chain` avoids `adder_correct`
  because a `condAdd` proof that took the `adder` row from the LEGACY theorem would be a chain
  one level deep, not two: the `majChain` / `umaChainRev` texts would leave the closure.  Each
  link therefore avoids the legacy rows of everything beneath it, which is what makes the depth
  of the ladder — five, six, seven levels — a mechanical fact.

The arithmetic-layer state equations are in the same second category, one level lower still:
`modmult_prefix_state_eq_from` is what `modMulConst_correct` transplants,
`modmult_inplace_candidate_state_eq` what `modMulInPlace_correct` transplants, and
`modmult_MCP_gate_apply_encode` what the legacy modexp step used.  A chained link that reached
any of them would have skipped the `.prog` texts entirely.

⚠ **`Gate.applyNat_shift_at_hi` is NOT in any `avoids` list, and must not be.**  It is the one
arithmetic-layer arrow §6 genuinely cites — an INDEX fact ("a shifted gate acts on `q ≥ off` as
the gate acts at `q − off`"), not a state equation.  `#deps_of` confirms it enters the closure
only at `modMulMCP_from_chain`, where the `@ shift(bits)` statement is.  Likewise
`cuccaro_adder_correct_full` is cited from §1 onward for WELL-TYPEDNESS only, so it cannot be
forbidden; the arithmetic it also proves is not what the chain reads.

## The lists were FOUND, not guessed

Every list below was read off `#deps_of <link> on [<63 candidates>]` (all 14 parsed `sh*Req`
blocks, all 7 leaf rows, all 11 links, all 12 composition rules, all 13 legacy routes) and then
pinned verbatim.  Do not shorten them.  Every name — positive and negative — must resolve, so a
renamed legacy theorem cannot make a negative silently vacuous; `ChainShor` transitively imports
`Proof` (which brings every `*_correct`) and the `Arithmetic/` bundles (which bring the three
`modmult_*` equations), so the imports must not be trimmed either.

Verify:  `LEAN_NUM_THREADS=2 lake build FormalRV.Audit.Vanilla.ChainLinksGate`
-/

/-! ## §1  LINK 1 — `majChain ⨾ umaChainRev` ⇒ the `adder` row  (`ChainAdder.lean`)

The only sequence rule that fits an arithmetic pair (`seqBasisWriter`; `seqBlind` is unusable
because a basis-writer middle forgets nothing).  The two leaves are the deepest rows of the lane,
proved directly from their parse, so the chain bottoms out here.

`avoids adder_correct`: the legacy row re-runs `cuccaro_adder_correct_full` inside a relabel and
cites NEITHER gadget's spec block (§9.1, §9.2). -/

#chain_gate FormalRV.QParamSpec.CorpusShor.adder_from_chain
  cites [
    -- the parsed blocks the link reads (change the `.prog` text ⇒ these change)
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    -- the two callee rows — the leaves of the whole lane
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- the middle/post writers, PINNED to the parsed `ensures` rather than restated
    FormalRV.QParamSpec.CorpusShor.midW_is_pinned,
    FormalRV.QParamSpec.CorpusShor.postW_is_pinned,
    FormalRV.QParamSpec.CorpusShor.mid_wires_iff,
    FormalRV.QParamSpec.CorpusShor.post_wires_sub,
    -- the composition rule and its channel side condition
    FormalRV.QParamSpec.SeqBasisWriter.SpecTriple.seqBasisWriter,
    FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair]
  avoids [
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! the same row on `adder_correct`'s own circuit — the twin every caller above takes. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain
  cites [
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    FormalRV.QParamSpec.CorpusShor.adder_from_chain,
    FormalRV.QParamSpec.SeqBasisWriter.SpecTriple.seqBasisWriter,
    FormalRV.QParamSpec.SeqBasisWriter.gateCom_pair]
  avoids [
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §2  LINK 2 — `prepMasked ⨾ adder ⨾ prepMasked` ⇒ the `condAdd` row  (`ChainCondAdd.lean`)

The first CALL-with-frame link: no sequence rule fits, because each statement binds its own
variables and is instantiated at different values.  `CellStep.ofCall` reads each callee's row
through `specTriple_meets` and steps the caller's cell list.

`avoids adder_correct`: LOAD-BEARING — this is the link that must take the `adder` row from
`adder_correct_via_chain`.  If it took `adder_correct` instead, `shMajChainReq` and
`shUmaChainRevReq` would leave the closure and the ladder would be one level deep. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.condAdd_from_chain
  cites [
    -- the parsed blocks, two levels deep
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    -- the callee rows: `prepMasked` (a leaf) and `adder` (the CHAINED twin, not the legacy row)
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.adder_from_chain,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- the composition rules
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCall,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.IsPairChannel.gateCom,
    FormalRV.QParamSpec.CallFrame.basisOf_meets,
    FormalRV.QParamSpec.SeqBasisWriter.SpecTriple.seqBasisWriter]
  avoids [
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §3a  LINK 3a — `condAdd(bits, base, 2^bits−N, flag)` ⇒ the `condSub` row
     (`ChainCAddModN.lean` §5)

A one-statement gadget: its whole body is ONE call to `condAdd`, so its row IS `condAdd`'s row
read at a different constant.  Gated separately because `cAddModN` cites it as a distinct callee.

`avoids condSub_correct` (its own legacy), `condAdd_correct` and `adder_correct` (the two rows
beneath it, which a shallower proof could have taken from the legacy route). -/

#chain_gate FormalRV.QParamSpec.CorpusShor.condSub_from_chain
  cites [
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCall,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.comp,
    FormalRV.QParamSpec.CallFrame.WindowLocal.applyNat,
    FormalRV.QParamSpec.CallFrame.IsPairChannel.gateCom]
  avoids [
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §3b  LINK 3b — `condAdd ⨾ compareConst ⨾ condSub ⨾ ctrlCompare ⨾ CX` ⇒ the `cAddModN` row

Four callee rows through `CellStep.ofCallCells` WITH WINDOWS: each callee sees the adder block
plus ONE flag wire and the rest rides as frame.  `cAddModN_arith` is cited and is NOT forbidden —
it is a lemma about NUMBERS (`(u + d·C) mod N`), not about the circuit.

`avoids cAddModN_chain`: LOAD-BEARING and specific — `cAddModN_chain` is the relabel engine the
legacy row runs the five stages' basis arithmetic inside.  Reaching it would mean the row was
proved from the CIRCUIT again, even if `cAddModN_correct` itself were not named. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain
  cites [
    -- the parsed blocks, four levels deep
    FormalRV.QParamSpec.CorpusShor.shCAddModNReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shCompareConstReq,
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    -- the four callee rows (two chained, two leaves) and everything under them
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_from_chain,
    FormalRV.QParamSpec.CorpusShor.compareConst_correct,
    FormalRV.QParamSpec.CorpusShor.ctrlCompare_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- the mod-N arithmetic that makes the five stages compose (a fact about numbers)
    FormalRV.QParamSpec.CorpusShor.cAddModN_arith,
    -- the composition rules
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.comp,
    FormalRV.QParamSpec.CallFrame.WindowLocal.applyNat,
    FormalRV.QParamSpec.CallFrame.WindowLocal.cnot,
    FormalRV.QParamSpec.CallFrame.IsPairChannel.gateCom]
  avoids [
    FormalRV.QParamSpec.CorpusShor.cAddModN_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §4  LINK 4 — `for w < bits: cAddModN(…)` ⇒ the `modMulConst` row
     (`ChainModMulConst.lean`)

The loop rule: `CellStep.range` over a cell list indexed by `k`, with one arithmetic step
(`mmAcc_step`) per iteration.  The legacy `modMulConst_correct` instead transplants the
`Arithmetic/` shift-and-add induction, which is why `modmult_prefix_state_eq_from` is forbidden
here: reaching it means the loop was priced from the CIRCUIT, not from the `cAddModN` row. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain
  cites [
    FormalRV.QParamSpec.CorpusShor.shModMulConstReq,
    FormalRV.QParamSpec.CorpusShor.shCAddModNReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shCompareConstReq,
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_from_chain,
    FormalRV.QParamSpec.CorpusShor.compareConst_correct,
    FormalRV.QParamSpec.CorpusShor.ctrlCompare_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- ★ the loop rule itself — this is the link that introduces it
    FormalRV.QParamSpec.CallFrame.CellStep.range,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep]
  avoids [
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.BQAlgo.modmult_prefix_state_eq_from,
    FormalRV.QParamSpec.CorpusShor.cAddModN_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §5  LINK 5 — `modMulConst ⨾ swapAccMult ⨾ modMulConst` ⇒ the `modMulInPlace` row
     (`ChainModMulInPlace.lean`)

Three FULL-WINDOW calls by `CellStep.seq`.  ⚠ This link is where the lane's one `requires` gap
lives: `modMulInPlace`'s parsed `requires` does not entail `modMulConst`'s conjunct
`∀ w < bits, 0 < (a·2^w) mod N` (counter-model `N = 2`), so the chained row carries the extra
`hnp : ∀ j, N ≠ 2^j`.  That is a hypothesis of the STATEMENT, not a dependency, so the gate is
unaffected — but it is the reason the legacy row (which needs no `hnp`) is not interchangeable.

`avoids modmult_inplace_candidate_state_eq`: the `Arithmetic/` state lemma `modMulInPlace_correct`
transplants.  Reaching it would mean the three calls were priced from the circuit. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain
  cites [
    FormalRV.QParamSpec.CorpusShor.shModMulInPlaceReq,
    FormalRV.QParamSpec.CorpusShor.shSwapAccMultReq,
    FormalRV.QParamSpec.CorpusShor.shModMulConstReq,
    FormalRV.QParamSpec.CorpusShor.shCAddModNReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shCompareConstReq,
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain,
    FormalRV.QParamSpec.CorpusShor.swapAccMult_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_from_chain,
    FormalRV.QParamSpec.CorpusShor.compareConst_correct,
    FormalRV.QParamSpec.CorpusShor.ctrlCompare_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.CellStep.range,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep]
  avoids [
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct,
    FormalRV.BQAlgo.modmult_inplace_candidate_state_eq,
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.BQAlgo.modmult_prefix_state_eq_from,
    FormalRV.QParamSpec.CorpusShor.cAddModN_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §6  LINK 6 — `encodeAdapter ⨾ modMulInPlace @ shift(bits) ⨾ encodeAdapter`
     ⇒ the `modMulMCP` row  (`ChainModMulMCP.lean`)

The shift embed.  The adapter's window is a UNION of two intervals, so its locality comes from a
per-wire predicate (`WindowLocal.ofGIn`) rather than an interval — this is the link that
introduces `ofGIn`, and its presence in the closure is what says the union window was handled.

⚠ `Gate.applyNat_shift_at_hi` is CITED here and deliberately absent from `avoids`: it is the one
arithmetic-layer arrow the chain needs, and it is an INDEX fact about `Gate.shift`, not a state
equation about the modular multiplier.  `modmult_MCP_gate_apply_encode` — the state equation the
legacy row transplants — IS forbidden. -/

#chain_gate FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain
  cites [
    -- all fourteen parsed blocks on the reachable call graph
    FormalRV.QParamSpec.CorpusShor.shModMulMCPReq,
    FormalRV.QParamSpec.CorpusShor.shEncodeAdapterReq,
    FormalRV.QParamSpec.CorpusShor.shModMulInPlaceReq,
    FormalRV.QParamSpec.CorpusShor.shSwapAccMultReq,
    FormalRV.QParamSpec.CorpusShor.shModMulConstReq,
    FormalRV.QParamSpec.CorpusShor.shCAddModNReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shCompareConstReq,
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    -- the callee rows and the whole ladder beneath them
    FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_pieces,
    FormalRV.QParamSpec.CorpusShor.encodeAdapter_correct,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain,
    FormalRV.QParamSpec.CorpusShor.swapAccMult_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_from_chain,
    FormalRV.QParamSpec.CorpusShor.compareConst_correct,
    FormalRV.QParamSpec.CorpusShor.ctrlCompare_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- the composition rules, plus the union-window locality and the shift arrow
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.CellStep.seq,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.specTriple_of_cellStep,
    FormalRV.BQAlgo.Gate.applyNat_shift_at_hi]
  avoids [
    FormalRV.QParamSpec.CorpusShor.modMulMCP_correct,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_channel,
    FormalRV.BQAlgo.modmult_MCP_gate_apply_encode,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct,
    FormalRV.BQAlgo.modmult_inplace_candidate_state_eq,
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.BQAlgo.modmult_prefix_state_eq_from,
    FormalRV.QParamSpec.CorpusShor.cAddModN_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §7  LINK 7 — the BRIDGE: the chained `modMulMCP` row as the gate's basis action
     (`ChainShor.lean` §1)

`mcpGateAction_from_chain` has the SAME statement as the arithmetic-layer
`modmult_MCP_gate_apply_encode`, and is the theorem that gets substituted into the modexp
induction.  It is the joint at which the whole seven-link ladder enters the program row, so it is
the single most important negative in the lane: `avoids modmult_MCP_gate_apply_encode` says the
bridge is not the equation it replaces.

⚠ Recorded honestly (§9.16): the bridge goes through `modMulMCP_from_chain_gate` — the
arithmetic-layer-gate specialisation of `modMulMCP_from_chain_pieces` — and NOT through
`modMulMCP_from_chain`, the corpus-lowering specialisation §6 gates.  Both specialise the same
`_pieces` theorem, so the row content and the ladder beneath are identical; but the two are
distinct constants, and a reader comparing §6's root with §7's cites list should see why the name
differs. -/

#chain_gate FormalRV.QParamSpec.CorpusShorRow.Chain.mcpGateAction_from_chain
  cites [
    FormalRV.QParamSpec.CorpusShor.shModMulMCPReq,
    FormalRV.QParamSpec.CorpusShor.shEncodeAdapterReq,
    FormalRV.QParamSpec.CorpusShor.shModMulInPlaceReq,
    FormalRV.QParamSpec.CorpusShor.shSwapAccMultReq,
    FormalRV.QParamSpec.CorpusShor.shModMulConstReq,
    FormalRV.QParamSpec.CorpusShor.shCAddModNReq,
    FormalRV.QParamSpec.CorpusShor.shCondAddReq,
    FormalRV.QParamSpec.CorpusShor.shCompareConstReq,
    FormalRV.QParamSpec.CorpusShor.shCondSubReq,
    FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq,
    FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq,
    FormalRV.QParamSpec.CorpusShor.shAdderReq,
    FormalRV.QParamSpec.CorpusShor.shMajChainReq,
    FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq,
    -- the chained row, at the gate width
    FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_gate,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain_pieces,
    FormalRV.QParamSpec.CorpusShor.encodeAdapter_correct,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_from_chain,
    FormalRV.QParamSpec.CorpusShor.modMulConst_from_chain,
    FormalRV.QParamSpec.CorpusShor.swapAccMult_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_from_chain,
    FormalRV.QParamSpec.CorpusShor.condAdd_from_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_from_chain,
    FormalRV.QParamSpec.CorpusShor.compareConst_correct,
    FormalRV.QParamSpec.CorpusShor.ctrlCompare_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct_via_chain,
    FormalRV.QParamSpec.CorpusShor.prepMasked_correct,
    FormalRV.QParamSpec.CorpusShor.majChain_correct,
    FormalRV.QParamSpec.CorpusShor.umaChainRev_correct,
    -- the rule that turns the row into cells, and the union-window locality below it
    FormalRV.QParamSpec.CallFrame.specTriple_meets,
    FormalRV.QParamSpec.CallFrame.CellStep.ofCallCells,
    FormalRV.QParamSpec.CallFrame.WindowLocal.ofGIn,
    FormalRV.BQAlgo.Gate.applyNat_shift_at_hi]
  avoids [
    -- ★ the equation this bridge REPLACES, and the legacy rows beneath it
    FormalRV.BQAlgo.modmult_MCP_gate_apply_encode,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_correct,
    FormalRV.QParamSpec.CorpusShor.modMulMCP_channel,
    FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct,
    FormalRV.BQAlgo.modmult_inplace_candidate_state_eq,
    FormalRV.QParamSpec.CorpusShor.modMulConst_correct,
    FormalRV.BQAlgo.modmult_prefix_state_eq_from,
    FormalRV.QParamSpec.CorpusShor.cAddModN_correct,
    FormalRV.QParamSpec.CorpusShor.cAddModN_chain,
    FormalRV.QParamSpec.CorpusShor.condSub_correct,
    FormalRV.QParamSpec.CorpusShor.condAdd_correct,
    FormalRV.QParamSpec.CorpusShor.adder_correct,
    sorryAx]

/-! ## §8  the ladder's DEPTH, as one build fact

Each link above avoids the legacy rows beneath it, so together they say: the closure of the
bridge reaches the `.prog` texts of `majChain`, `umaChainRev`, `prepMasked`, `compareConst`,
`ctrlCompare`, `swapAccMult` and `encodeAdapter` — the seven gadgets with no callee — and does so
WITHOUT passing through a single one of the eight legacy per-row proofs.  Change any of those
seven `spec` blocks in `50_Shor.prog` and §7 breaks; §9 shows the legacy route does not.
-/

/-! ## §9  THE DEFECT, AS A FACT OF THE BUILD — no legacy row rests on its callee's spec

★★★★★★ `#chain_gate_rejects R cites [Q] avoids []` succeeds exactly when `Q` is NOT in `R`'s
closure.  One line per (legacy row, callee parsed block) pair — one positive each, so each line
is a precise statement about ONE block, not "at least one of these is missing".

`#deps_of` on the eight legacy rows reports closures containing their OWN `sh*Req` and nothing
else from this list: rewrite any callee's `ensures` in the artifact and every one of them still
compiles.  That is the insensitivity the chained twins remove. -/

-- §9.1–9.2  `adder_correct` rests on neither gadget it sequences
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.adder_correct
  cites [FormalRV.QParamSpec.CorpusShor.shMajChainReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.adder_correct
  cites [FormalRV.QParamSpec.CorpusShor.shUmaChainRevReq] avoids []

-- §9.3–9.4  `condAdd_correct` rests on neither of its two callees
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.condAdd_correct
  cites [FormalRV.QParamSpec.CorpusShor.shAdderReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.condAdd_correct
  cites [FormalRV.QParamSpec.CorpusShor.shPrepMaskedReq] avoids []

-- §9.5  `condSub_correct` does not rest on the `condAdd` block its body is one call to
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.condSub_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCondAddReq] avoids []

-- §9.6–9.9  `cAddModN_correct` rests on none of its FOUR callees
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.cAddModN_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCondAddReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.cAddModN_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCompareConstReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.cAddModN_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCondSubReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.cAddModN_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCtrlCompareReq] avoids []

-- §9.10  `modMulConst_correct` does not rest on the `cAddModN` block its loop body calls
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulConst_correct
  cites [FormalRV.QParamSpec.CorpusShor.shCAddModNReq] avoids []

-- §9.11–9.12  `modMulInPlace_correct` rests on neither of its two callees
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct
  cites [FormalRV.QParamSpec.CorpusShor.shModMulConstReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulInPlace_correct
  cites [FormalRV.QParamSpec.CorpusShor.shSwapAccMultReq] avoids []

-- §9.13–9.14  `modMulMCP_correct` rests on neither of its two callees
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulMCP_correct
  cites [FormalRV.QParamSpec.CorpusShor.shModMulInPlaceReq] avoids []
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulMCP_correct
  cites [FormalRV.QParamSpec.CorpusShor.shEncodeAdapterReq] avoids []

-- §9.15  the arithmetic-layer equation the bridge replaces rests on NO parsed block at all
#chain_gate_rejects FormalRV.BQAlgo.modmult_MCP_gate_apply_encode
  cites [FormalRV.QParamSpec.CorpusShor.shModMulMCPReq] avoids []

/-! §9.16  ⚠ the one honest shape gap in §7 — recorded, not papered over.

The bridge takes the `modMulMCP` row from `modMulMCP_from_chain_gate`, not from
`modMulMCP_from_chain`.  Both are one-line specialisations of `modMulMCP_from_chain_pieces` (the
gate width vs. the corpus lowering), so the SPEC content and the six links beneath are the same;
but they are distinct constants, and a reader comparing §6's root with §7's cites list should see
why the name differs.  This line makes that a build fact rather than a comment. -/
#chain_gate_rejects FormalRV.QParamSpec.CorpusShorRow.Chain.mcpGateAction_from_chain
  cites [FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain] avoids []

/-! ## §10  self-tests — the gate can still see a leak

Not defects: these assert the MACHINERY is live in this file, by asking for a rejection that must
happen.  If `majChain_correct` ever left `adder_from_chain`'s closure — the chain's deepest
citation — the first line would start FAILING, which is the alarm we want. -/
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.adder_from_chain
  cites [] avoids [FormalRV.QParamSpec.CorpusShor.majChain_correct]
#chain_gate_rejects FormalRV.QParamSpec.CorpusShor.modMulMCP_from_chain
  cites [] avoids [FormalRV.QParamSpec.CorpusShor.encodeAdapter_correct]
