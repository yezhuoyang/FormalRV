# GidneyEkera2021: Arithmetic/Swap

[Back to semantic index](../../README.md)

Swap contracts exchange the intended register values while preserving the surrounding state. Relocated wires and spectators must agree with the parsed row.

**Reading example:** `(a,b,spectator)` becomes `(b,a,spectator)`; proving only the first two values would miss unintended changes elsewhere.

- [HoareSharedSwapRow](HoareSharedSwapRow.lean)
