# Gidney2025 · Whole-program correctness

[Paper audit](../../README.md) · [semantic guide](../README.md)

Assemble the prime loop, final cleanup, state preparation and Fourier readout from their contracts. The top state row and outcome theorem are separate; success still assumes the paper’s Assumption 2.

**Example.** The success derivation is (1−δ)·p_ideal ≤ p_program with p_ideal ≥ 1/6 and δ ≤ 1/4, hence p_program ≥ 1/8.

Start with [TopRow4](TopRow4.lean) and [TopNonvacuous](TopNonvacuous.lean). The [compilation guide](../Compilation/README.md) adds synthesis and located-noise bounds.

**Accumulator against the ideal word (S2 stage 6, T4).** [IdealWord](IdealWord.lean) defines the exact value `fExact`, the truncated modulus `tModN` and the ideal word `eI`. [AccumulatorDeviation](AccumulatorDeviation.lean) proves that the program's word `eA` is within cyclic distance `accDelta` (168,516 at the RSA-2048 point, of 4,753,864,465) of `eI` for every exponent word and mask value, under the parsed `requires` and the reconstruction law `CrtUnits` of the prime table, which the `requires` does not state ([Primes](../Primes/README.md)).

**Masked state against the ideal masked state (S2 stage 6, T5).** [MaskedStateDistance](MaskedStateDistance.lean) defines the masked state `wordKet u e` that holds a word `e` (the uniform superposition over the exponent and the mask value) and the squared distance `wordDist` of two of them. For each exponent both `eA` and `eI` run over a cyclic interval of `2^maskBits` words, and the two intervals start within `accDelta` of each other, so they differ in at most `2·accDelta` words: `wordDist u (eA T u) (eI u) ≤ 2·accDelta/2^maskBits` (`wordDist_eA_eI_le`), under the hypotheses of T4 and no other. The word-level form `wordDist_le_of_offsets` shows what is used: the mask fits the modulus (`2^maskBits ≤ trunc`, conjunct 11), so distinct mask values give distinct labels.

<details>
<summary>Proof modules (56)</summary>

- [AccumulatorDeviation](AccumulatorDeviation.lean)
- [ApproxBasis](ApproxBasis.lean)
- [ApproxBasis2](ApproxBasis2.lean)
- [ApproxBlock](ApproxBlock.lean)
- [ApproxLab](ApproxLab.lean)
- [ApproxLower](ApproxLower.lean)
- [ApproxLower2](ApproxLower2.lean)
- [ApproxReq](ApproxReq.lean)
- [ApproxReq2](ApproxReq2.lean)
- [ApproxRow](ApproxRow.lean)
- [ApproxRun1](ApproxRun1.lean)
- [ApproxRun2](ApproxRun2.lean)
- [ApproxRun3](ApproxRun3.lean)
- [BitAndValue](BitAndValue.lean)
- [FullSemanticCorrectness](FullSemanticCorrectness.lean)
- [HoareAudit](HoareAudit.lean)
- [HoareTailRow](HoareTailRow.lean)
- [HoareTailWindow](HoareTailWindow.lean)
- [HoareWrappedRows](HoareWrappedRows.lean)
- [IdealWord](IdealWord.lean)
- [MaskedStateDistance](MaskedStateDistance.lean)
- [ScatterBand](ScatterBand.lean)
- [ScatterBandFramed](ScatterBandFramed.lean)
- [SemanticProof](SemanticProof.lean)
- [TailFramedActs](TailFramedActs.lean)
- [TailFramedRow](TailFramedRow.lean)
- [TailFramedRun](TailFramedRun.lean)
- [TailFramedStages](TailFramedStages.lean)
- [TailPair](TailPair.lean)
- [TailStage](TailStage.lean)
- [TopChain](TopChain.lean)
- [TopChain2](TopChain2.lean)
- [TopChain3](TopChain3.lean)
- [TopCross](TopCross.lean)
- [TopDist](TopDist.lean)
- [TopDist2](TopDist2.lean)
- [TopEns](TopEns.lean)
- [TopFrame](TopFrame.lean)
- [TopLower](TopLower.lean)
- [TopLower2](TopLower2.lean)
- [TopMz](TopMz.lean)
- [TopNonvacuous](TopNonvacuous.lean)
- [TopOrtho](TopOrtho.lean)
- [TopOutcome](TopOutcome.lean)
- [TopPrep](TopPrep.lean)
- [TopQftBr](TopQftBr.lean)
- [TopQftStage](TopQftStage.lean)
- [TopQftVec](TopQftVec.lean)
- [TopReq](TopReq.lean)
- [TopRow](TopRow.lean)
- [TopRow2](TopRow2.lean)
- [TopRow3](TopRow3.lean)
- [TopRow4](TopRow4.lean)
- [TopStageL](TopStageL.lean)
- [TopStart](TopStart.lean)
- [TwoSemanticsBridge](TwoSemanticsBridge.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
