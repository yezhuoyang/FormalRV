# Gidney2025 · Whole-program correctness

[Paper audit](../../README.md) · [semantic guide](../README.md)

Assemble the prime loop, final cleanup, state preparation and Fourier readout from their contracts. The top state row and outcome theorem are separate. The outcome theorem (`top_outcomes_of_assumption2`, [TopRow4](TopRow4.lean)) names two hypotheses besides the parsed `requires`:

- `Assumption2 u` is **the paper’s Assumption 2** (main.tex l.785-792), stated on the instance’s ideal masked state read by the exact Fourier transform ([TopAssumption2](TopAssumption2.lean)): `(1 − S)·idealMass ≤ maskedIdealMass`, with `S = 2^maskBits/(N >> t)`. The paper supports it numerically and does not prove it; neither does this audit.
- `SuccessMargin u` is a numeric inequality on the instance’s parameters, proved at the RSA-2048 point.

**The readout gap (S2 stage 6, theorem T7) is proved, not assumed.** [TopReadoutGap](TopReadoutGap.lean), `readoutGap_of_top`: from the parsed `requires`, `√maskedIdealMass − 2π·(mx + my)/2^gradBits ≤ √(mass of the ideal word under the program’s banded readout)`. The readouts: adaptive phase readouts are isometries, and at operator distance at most the sum of their stage phase differences ([AdaptiveReadout](../../../../QParamSpec/Basis/Readout/AdaptiveReadout.lean)); the program’s two readouts, written as such kernels, are within `2π·(mx + my)/2^gradBits` of the two exact Fourier transforms on every joint input (`ampK_eq_kern`, `top_readout_dist`, over [QftReadPhaseBanded](../Readout/Fourier/QftReadPhaseBanded.lean)). The labels: the two data words of a member’s label are the two words of its exponent (`xw_Q1_mz`, `xw_Q2_mz`); after the readouts the label does not read the exponent and holds the accumulator word on the measured stage’s records (`labK_congr`, `labK_rec`), so a branch is a sum over the accumulator words of squared class sums (`wordVec_normSq_classes`). Both masses are then sums of the same class inputs through the program’s kernels and through the exact ones (`wordMassOn_eq_class`, `maskedIdealMassOn_eq_class`), and the operator distance bounds the difference of their roots (`AdaptiveReadout.sqrt_classMass_sub_le`). It uses the layout and width conjuncts (`TopNum`) and the mask conjuncts (`2^maskBits ≤ trunc ≤ 2^f`, `trunc = Mtrunc(modN, shT) ≥ 1`); no numeric side condition.

**The ideal masked mass is the Ekerå–Håstad probability when nothing is masked (S2 stage 6, theorem T8).** [TopAssumption2Faithful](TopAssumption2Faithful.lean), `maskedIdealMass_unmasked`: with `maskBits = 0` and `shT = 0`, for a base coprime to the modulus, `h·g^d ≡ 1` and the order guard of `ModularFourier.modular_fourier_sum_eq_ehProb`, `maskedIdealMass u = idealMass u`. It is a check of the definition `Assumption2` is stated with; the success bound does not use it.

**Example.** The success derivation is √p_program ≥ √((1−S)/6) − η − √(2δ/W): the masked ideal mass is at least (1−S)·p_ideal with p_ideal ≥ 1/6 (Assumption 2), the banded readout loses at most η = 2π(mx+my)/2^gradBits in the root (T7), and the program’s masked state is within 2δ/W of the ideal one (T1–T6). At the RSA-2048 point this gives p_program ≥ 13/100 ≥ 1/8.

Start with [TopRow4](TopRow4.lean) and [TopNonvacuous](TopNonvacuous.lean). The [compilation guide](../Compilation/README.md) adds synthesis and located-noise bounds.

**Accumulator against the ideal word (S2 stage 6, T4).** [IdealWord](IdealWord.lean) defines the exact value `fExact`, the truncated modulus `tModN` and the ideal word `eI`. [AccumulatorDeviation](AccumulatorDeviation.lean) proves that the program's word `eA` is within cyclic distance `accDelta` (168,516 at the RSA-2048 point, of 4,753,864,465) of `eI` for every exponent word and mask value, under the parsed `requires` alone (`eA_near_eI_of_top`). The reconstruction law `CrtUnits` of the prime table ([Primes](../Primes/README.md)) is the 65th and last conjunct of the `requires` since 2026-10-11 (finding S12 of the [soundness audit](../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md)): `c64` pins the conjunct to the parse and `crtUnits_of_top` reads the law off it. The forms that take the law as a hypothesis on the tables are kept (`eA_near_eI_of_crtUnits`, `eA_near_eI_on_S2`); the forms from the `requires` are `eA_near_eI_of_top` and `eA_near_eI_on_S2_of_top`.

**Masked state against the ideal masked state (S2 stage 6, T5).** [MaskedStateDistance](MaskedStateDistance.lean) defines the masked state `wordKet u e` that holds a word `e` (the uniform superposition over the exponent and the mask value) and the squared distance `wordDist` of two of them. For each exponent both `eA` and `eI` run over a cyclic interval of `2^maskBits` words, and the two intervals start within `accDelta` of each other, so they differ in at most `2·accDelta` words: `wordDist u (eA T u) (eI u) ≤ 2·accDelta/2^maskBits`, from the parsed `requires` alone (`wordDist_eA_eI_le_of_top`; `wordDist_eA_eI_le` is the form with `CrtUnits` as a hypothesis). The word-level form `wordDist_le_of_offsets` shows what is used: the mask fits the modulus (`2^maskBits ≤ trunc`, conjunct 11), so distinct mask values give distinct labels.

**Success mass against the ideal word's, under the program's readout (S2 stage 6, T6).** [TopFamChain](TopFamChain.lean) composes the measured accumulator, the gradient preparation and the two readouts on any family of labels whose discrete-log band and records are clear (`fam_chain_inv`; `TopChain3.chain_inv` is the same composition at the program's family). [TopFamComplete](TopFamComplete.lean) proves the readout complete on every such family: the branch vectors' squared norms add up to the family's (`fam_complete`), because the four commands preserve the trace (`readout_trace`). [TopWordMass](TopWordMass.lean) defines `wordMassOn good u e`, the mass of an event `good` on the two readout words for the masked state holding the word `e` under that readout, and `wordMass u e`, its value at the parsed event (`progMass T u = wordMass u (eA T u)` by definition); it proves `√(mass of e) ≥ √(mass of e') − √(wordDist e e')` for any two words and any event (`sqrt_wordMassOn_sub_le`), hence `√progMass ≥ √(wordMass eI) − √(2·accDelta/2^maskBits)` from the parsed `requires` alone (`sqrt_progMass_ge_of_top`, squared in `progMass_ge_sq_of_top`; `sqrt_progMass_ge_of_crtUnits` and `progMass_ge_sq_of_crtUnits` are the forms with `CrtUnits` as a hypothesis). What remains between this and the success bound is the ideal word's mass `wordMass u (eI u)`: [TopAssumption2](TopAssumption2.lean) (T9) bounds it by the paper's Assumption 2 and the readout gap of T7, and gives `√progMass ≥ √((1 − S)/6) − readoutEta − √(2·accDelta/2^maskBits)` (`sqrt_progMass_ge_of_assumption2`), hence `1/8 ≤ progMass` under the instance's margin (`progMass_ge_eighth_of_assumption2`).

**The readout's frequency and the event (S2 stage 6, the exact part of T7; finding S14).** [TopQftKernel](TopQftKernel.lean): with at least as many gradient bits as data bits, the weight `qφ Q r f` of a reading `r` is `exp(2πi·x·r/2^w)/√(2^w)` on the data word `x` (`qφ_kernel`, from [QftReadPhaseKernel](../Readout/Fourier/QftReadPhaseKernel.lean)): the reading is the frequency itself. Since 2026-10-11 the program's `outcomes` column reads the two record words as recorded (finding S14 of the [soundness audit](../../../../../docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md): it applied `wordRev` to them before, so the event tested the pair at the bit reversals of the frequencies). [TopOutcome](TopOutcome.lean) evaluates the parsed event accordingly (`t_source_event_iff`, `t_source_outcome_iff`: the good-pair test at the two record words, the first nonzero), and the event `goodM u M` of [TopDist](TopDist.lean) is `EHGoodPair (mx − my) my ehLogD (M % 2^mx) (M / 2^mx) ∧ M % 2^mx ≠ 0`. T5 and T6 above do not depend on the event. With fewer gradient bits than data bits, as at the paper point, the readout is the banded transform; the bound for it is theorem T7, carried by the success theorem of [TopRow4](TopRow4.lean) as the named hypothesis `ReadoutGap`.

<details>
<summary>Proof modules (66)</summary>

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
- [SemanticEnforcement](SemanticEnforcement.lean)
- [SemanticProof](SemanticProof.lean)
- [TailFramedActs](TailFramedActs.lean)
- [TailFramedRow](TailFramedRow.lean)
- [TailFramedRun](TailFramedRun.lean)
- [TailFramedStages](TailFramedStages.lean)
- [TailPair](TailPair.lean)
- [TailStage](TailStage.lean)
- [TopAssumption2](TopAssumption2.lean)
- [TopAssumption2Faithful](TopAssumption2Faithful.lean)
- [TopChain](TopChain.lean)
- [TopChain2](TopChain2.lean)
- [TopChain3](TopChain3.lean)
- [TopCross](TopCross.lean)
- [TopDist](TopDist.lean)
- [TopDist2](TopDist2.lean)
- [TopEns](TopEns.lean)
- [TopFamChain](TopFamChain.lean)
- [TopFamComplete](TopFamComplete.lean)
- [TopFrame](TopFrame.lean)
- [TopLower](TopLower.lean)
- [TopLower2](TopLower2.lean)
- [TopMz](TopMz.lean)
- [TopNonvacuous](TopNonvacuous.lean)
- [TopOrtho](TopOrtho.lean)
- [TopOutcome](TopOutcome.lean)
- [TopPrep](TopPrep.lean)
- [TopQftBr](TopQftBr.lean)
- [TopQftKernel](TopQftKernel.lean)
- [TopQftStage](TopQftStage.lean)
- [TopQftVec](TopQftVec.lean)
- [TopReadoutGap](TopReadoutGap.lean)
- [TopRecover](TopRecover.lean)
- [TopRecoverRow](TopRecoverRow.lean)
- [TopReq](TopReq.lean)
- [TopRow](TopRow.lean)
- [TopRow2](TopRow2.lean)
- [TopRow3](TopRow3.lean)
- [TopRow4](TopRow4.lean)
- [TopStageL](TopStageL.lean)
- [TopStart](TopStart.lean)
- [TopWordMass](TopWordMass.lean)
- [TwoSemanticsBridge](TwoSemanticsBridge.lean)

</details>

For current theorem scope and the dated September closure record, see the [semantic guide](../README.md). Older progress notes are retained in its linked reports; they are not current completion counts.
