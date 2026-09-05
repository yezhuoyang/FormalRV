# GE program composition pass — 2026-09-05

## Result and precise scope

The requested file remains `Audit/GidneyEkera2021/60_GE2021.draft_critiqr.prog`. Its program and common specs are read through its shared include by checked parser bindings. The new `HoareProgram` binds that exact path, pins the positions and names of its final two calls, and pins the physical record rebase to `ctrl + 1`. The suffix is lowered with one arbitrary array environment throughout; it does not silently replace caller tables with `[]`.

`HoareProgram.suffix_cleanup_and_frame` consumes the actual exponent-measurement loop and actual readout loop using `Triple.seq`. It proves that every input matrix with a clean terminal measurement-record band and named scratch cells produces a zero exponent band and preserves those scratch cells. Coherence, entanglement, initial target contents, and readout-record contents are not restricted. The named scratch cells must lie outside writes. All bounds and band separations are explicit.

This is an actual suffix contract. It is **not** a complete `ge2021Ideal` contract: the earlier six statements must still establish the terminal record and scratch invariant. In particular, the coherent lookup/add/unlookup chain has not been connected to that invariant. No final probability bound is proved or assumed by the new suffix theorem.

## Source defects corrected

1. **Uninherited runway geometry.** `60_GE2021.shared.prog` top at lines 204–225 and intermediate specs at 448, 485, 525, 564 now carry the existing callee restrictions: positive bits/gSep/pieceLen/W, `gSep ≤ pieceLen`, and `W ≤ gSep*pieceCount(bits,gSep)`. These constraints were already required by `gLaRunwayAt`. Before propagation, a top layout could allocate a runway narrower than the initial coset register, or admit QROM writes beyond that runway. Example arithmetic: bits=100,gSep=100,pieceLen=1 gives regWidth=3. Bodies and gate counts were not edited.

2. **Contradictory QROM ordering.** The former QROM spec required `ancBase+d ≤ posBase`. Its actual caller places its runway before the address workspace and passes `posBase=runBase+pieces*pieceLen`. `HoareGeometry.previous_order_rejects_caller` proves the contradiction from positive address width and the caller's register bound. The corrected QROM precondition permits its complete target region before the address workspace or after the ancillas, with independent control and record separation.

3. **Wrong target writer.** The former QROM spec described `posBase + posStride*i`; its actual circuit writes `posBase + segStride*(i/segLen) + posStride*(i%segLen)`. At the runway's first segment boundary these differ: `HoareGeometry.previous_linear_target_rejects_gap` proves the discrepancy. New source definitions `segWord` and `segExtent` at lines 46–47 encode the sparse target bits inside their physical contiguous extent. The input and output kets explicitly require unused gap wires to be zero. The new QROM contract at line 737 requires injective target indices, target inclusion in the extent, and whole-region separation. It retains the same coherent table-XOR outcome; no table relation or probability target was weakened.

4. **Historical width defect already repaired.** The live standalone `ge2021Unlookup` and `gLaRunwayAt` specs already had `1 < w`, so this pass did not duplicate that source repair. Two new `HoareGeometry` extraction lemmas derive positive `w/2` from those actual parsed preconditions. The stale `ChainUnlookupGate` header claiming that the source only required `0 < w` was corrected.

## Existing proofs reused and obsolete code removed

- Shared `Hoare/PairSupport.lean` adapts actual off-diagonal pair support to a universal local contract using the existing `expand_outerOf`, `entries_of_stab`, and cell projectors. Diagonal basis-state correctness alone is not used as a universal lift.
- Shared `Hoare/ExpMeasureSupport.lean` proves `emLoop_zero_source` and `emLoop_frame` using the already-proved coherent `emLoop_pair` and existing `emAct_src`, `emAct_off`, and `emFold_off` actions.
- Shared `Hoare/Readout.lean` adds `writeCell_frame` and `roLoop_frame`. They reuse the actual record-write pair action and canonical bounded-loop rule. The readout source can overlap named fixed cells; only record writes must avoid them.
- `Semantic/SegCohTransport.lean` keeps the general source-to-source circuit elaboration equality. The former GE/Lookup spec-field equalities are false after the corrected segmented writer and were removed, together with their GE row wrapper. The useful old result is now `geSeg_straight_prepared`, explicitly about Lookup's straight-layout prepared assertion on the actual GE circuit, under its original ordered-layout and target-equality hypotheses. It is not counted as an unrestricted proof of the new GE spec.
- `Semantic/OutcomesChain.lean` no longer defines `Junction`, `junction_at_one_ctx`, `chain_of_eight`, or `ge2021Ideal_outcomes_via_chain`. Search found no external theorem callers; their only consumer was the same file's self-referential dependency gate. That gate was removed. Exact eight-statement lowering, general outcome algebra, and source/context regression facts remain.

## Residual proof obligations and trust limits

- The new `segWord` assertion still needs a direct denotation/channel bridge to the existing `Examples.Lookup.SegCohNonConst.segChan_run_gen`. The retained circuit transport does not prove that bridge. This gap is visible instead of being hidden by a straight-layout assertion equality.
- The real lookup/add/unlookup, multiply-add, multiplication, and modular-exponentiation composition is still needed for the complete top cleanup. Old `ge2021Unlookup_from_chain` proves a prepared measurement-ledger result for assembled `unlCom`; its body-lowering and coherent-state connections are separate obligations, as retained in `ChainUnlookupGate`.
- The old top-level outcome wrapper assumed all eight body bridges, seven junctions, and `hborn`. Removing it does not remove an established end-to-end probability proof; there was none there.
- The table entries still lack a modular arithmetic contract and the exact T/Tbar phase-correction relationship. The current 1/8 good-pair event remains unchanged and unproved. No speculative table values were added.
- The parser/reflection source-binding trust boundary and rebuild freshness remain the repository's existing mechanism. Direct Lean checks validate kernel proofs; root's final normal/fresh aggregate builds and compiler byte comparisons establish integration freshness.

## Validation

Direct Lean checks use `LEAN_NUM_THREADS=2`, with no new axioms, `sorry`, `native_decide`, manual olean exports, or full Lake builds in this lane. All lane direct checks passed without warnings: PairSupport (4 gates), ExpMeasureSupport (3), shared Readout including the new frame facts (4), narrowed SegCohTransport, retained OutcomesChain (24), HoareGeometry (7), and the final arbitrary-array-environment HoareProgram (5). The final suffix endpoint uses the actual source-rebased record argument. `Audit/Hoare.lean` imports the new program module. Functional sources were frozen before the root final aggregate build. Root coordinates all dependency exports and final aggregate checking. Compiler synchronization and exact source byte comparison are root/compiler-lane tasks.