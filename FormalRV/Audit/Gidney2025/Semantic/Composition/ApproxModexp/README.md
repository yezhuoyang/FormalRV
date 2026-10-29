# Gidney2025 · Whole program: approximate modular exponentiation

[Paper audit](../../../README.md) · [semantic guide](../../README.md) · [Whole-program correctness](../README.md)

The approximate modular exponentiation `gApproxModexp(cb)`: the mask gadget `scatterBand` and its spectator-framed row (`ScatterBand`, `ScatterBandFramed`), the parsed row and its callees' requirements (`ApproxReq`, `ApproxReq2`), its master labels and member writers (`ApproxLab`, `ApproxBasis`, `ApproxBasis2`, `ApproxBlock`), the run of the mask, the prime loop and the tail on its family (`ApproxRun1`, `ApproxRun2`, `ApproxRun3`), the framed row (`ApproxRow`) and the lowering of the parsed call (`ApproxLower`, `ApproxLower2`).

<details>
<summary>Proof modules (14)</summary>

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
- [ScatterBand](ScatterBand.lean)
- [ScatterBandFramed](ScatterBandFramed.lean)

</details>
