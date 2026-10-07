# Inverse quantum Fourier transform

The inverse QFT converts phase information into computational-basis outcomes. This folder connects the concrete circuit with the ideal Fourier transform and its resource counts.

## A small example

For $`N=2^n`$, $`F_N^{-1}|x\rangle=N^{-1/2}\sum_{y=0}^{N-1}e^{-2\pi ixy/N}|y\rangle`$. In particular, a uniform positive superposition maps to $`|0\rangle`$.

Exact circuit correctness, truncation/synthesis error and physical implementation cost are separate claims. See [QPE](../QPE/README.md) for the caller.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [IQFTDef.lean](IQFTDef.lean)
- [IQFTCorrectness.lean](IQFTCorrectness.lean)
- [IQFTRecursiveArbitrary.lean](IQFTRecursiveArbitrary.lean)
- [IQFTCircuitCorrectness.lean](IQFTCircuitCorrectness.lean)
- [AQFTCompile.lean](AQFTCompile.lean)
- [IQFTDefinitions.lean](IQFTDefinitions.lean)
- [ControlledRzCommute.lean](ControlledRzCommute.lean)
