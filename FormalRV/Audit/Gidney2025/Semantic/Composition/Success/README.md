# Gidney2025 · Whole program: success bound

[Paper audit](../../../README.md) · [semantic guide](../../README.md) · [Whole-program correctness](../README.md)

The success bound of finding S2, stage 6: the ideal word and the accumulator's distance from it (`IdealWord`, `AccumulatorDeviation`, theorem T4), the distance of the masked states (`MaskedStateDistance`, T5), the readout on any admitted family and the success mass (`TopFamChain`, `TopFamComplete`, `TopWordMass`, T6), the readout at full precision and the readout gap (`TopQftKernel`, `TopReadoutGap`, T7), the faithfulness of the ideal masked mass (`TopAssumption2Faithful`, T8), the paper's Assumption 2 and the success mass it gives (`TopAssumption2`, T9), and the single-shot recoverable event (`TopRecover`, `TopRecoverRow`).

[SharpMass](SharpMass.lean) reads the recoverable event through its complement: the failure mass of a normalised state is at most `(√f + √(2δ/W))²` (`progMassOn_ge_compl`, `progMassOn_recEv_sharp`). It gives nothing at the good-pair event, whose mass is about `1/6`.

<details>
<summary>Proof modules (13)</summary>

- [AccumulatorDeviation](AccumulatorDeviation.lean)
- [IdealWord](IdealWord.lean)
- [MaskedStateDistance](MaskedStateDistance.lean)
- [SharpMass](SharpMass.lean)
- [TopAssumption2](TopAssumption2.lean)
- [TopAssumption2Faithful](TopAssumption2Faithful.lean)
- [TopFamChain](TopFamChain.lean)
- [TopFamComplete](TopFamComplete.lean)
- [TopQftKernel](TopQftKernel.lean)
- [TopReadoutGap](TopReadoutGap.lean)
- [TopRecover](TopRecover.lean)
- [TopRecoverRow](TopRecoverRow.lean)
- [TopWordMass](TopWordMass.lean)

</details>
