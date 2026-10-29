# Gidney2025 · Prime loop: branch-invariant stages

[Paper audit](../../../../README.md) · [semantic guide](../../../README.md) · [Coherent composition over primes](../README.md)

The unit's calls as stages of the branch invariant: spectator-local stages and those that write or read records (`OnePrimeStages`, `OnePrimeStages2`), the first loop (`OnePrimeStage1`), the second loop and its reversal (`OnePrimeLoop2Stage`), the third loop as a branching stage (`OnePrimeStage3`, `OnePrimeStage3b`), the fourth loop (`OnePrimeStage4`), the reverse third loop as a keyed stage (`OnePrimeStage5`, `OnePrimeStage5b`, `OnePrimeStage5c`), the merge of the third loop's branches (`OnePrimeMerge`) and the wires each call forgets (`OnePrimeRests`, `OnePrimeRestsB`).

<details>
<summary>Proof modules (13)</summary>

- [OnePrimeLoop2Stage](OnePrimeLoop2Stage.lean)
- [OnePrimeMerge](OnePrimeMerge.lean)
- [OnePrimeRests](OnePrimeRests.lean)
- [OnePrimeRestsB](OnePrimeRestsB.lean)
- [OnePrimeStage1](OnePrimeStage1.lean)
- [OnePrimeStage3](OnePrimeStage3.lean)
- [OnePrimeStage3b](OnePrimeStage3b.lean)
- [OnePrimeStage4](OnePrimeStage4.lean)
- [OnePrimeStage5](OnePrimeStage5.lean)
- [OnePrimeStage5b](OnePrimeStage5b.lean)
- [OnePrimeStage5c](OnePrimeStage5c.lean)
- [OnePrimeStages](OnePrimeStages.lean)
- [OnePrimeStages2](OnePrimeStages2.lean)

</details>
