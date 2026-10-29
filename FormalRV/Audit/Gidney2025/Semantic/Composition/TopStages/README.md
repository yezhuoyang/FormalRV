# Gidney2025 · Whole program: stages of the top chain

[Paper audit](../../../README.md) · [semantic guide](../../README.md) · [Whole-program correctness](../README.md)

The stages the top chain reads besides the approximate modexp: branch-invariant stages through positive linear maps (`TopStageL`, `TopCross`), the measured stage `mzDescending` (`TopMz`), the gradient frame and the readout row in it (`TopFrame`, `TopOrtho`, `TopQftVec`, `TopQftStage`, `TopQftBr`), and the gradient preparation as the entry into the frame (`TopPrep`).

<details>
<summary>Proof modules (9)</summary>

- [TopCross](TopCross.lean)
- [TopFrame](TopFrame.lean)
- [TopMz](TopMz.lean)
- [TopOrtho](TopOrtho.lean)
- [TopPrep](TopPrep.lean)
- [TopQftBr](TopQftBr.lean)
- [TopQftStage](TopQftStage.lean)
- [TopQftVec](TopQftVec.lean)
- [TopStageL](TopStageL.lean)

</details>
