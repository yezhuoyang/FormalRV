# CainXu2026: Composition

[Back to semantic index](../README.md)

Composition applies the sequential Hoare rule: a callee's postcondition must establish the next callee's precondition, with the rest of the state framed through.

```math
\frac{\{P\}\ C_1\ \{R\}\qquad\{R\}\ C_2\ \{Q\}}{\{P\}\ C_1;C_2\ \{Q\}}
```

The linked modules supply the program-specific assertions and side conditions.

- [FrameInEnsures](FrameInEnsures.lean)
- [HoareFinalCleanup](HoareFinalCleanup.lean)
- [HoareProgram](HoareProgram.lean)
- [HoareTerminalMeasured](HoareTerminalMeasured.lean)
- [ProgramProof](ProgramProof.lean)
