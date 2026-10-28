# Textbook: Composition

[Back to semantic index](../README.md)

Composition applies the sequential Hoare rule: a callee's postcondition must establish the next callee's precondition, with the rest of the state framed through.

```math
\frac{\{P\}\ C_1\ \{R\}\qquad\{R\}\ C_2\ \{Q\}}{\{P\}\ C_1;C_2\ \{Q\}}
```

The linked modules supply the program-specific assertions and side conditions.

- [ChainCAddModN](ChainCAddModN.lean)
- [ChainCondAdd](ChainCondAdd.lean)
- [ChainModMulConst](ChainModMulConst.lean)
- [ChainModMulInPlace](ChainModMulInPlace.lean)
- [ChainModMulMCP](ChainModMulMCP.lean)
- [ChainShor](ChainShor.lean)
- [ControlLift](ControlLift.lean)
- [ControlMatrixLift](ControlMatrixLift.lean)
- [CtrlDescend](CtrlDescend.lean)
- [EmbedOuterRelabel](EmbedOuterRelabel.lean)
- [ModexpInduction](ModexpInduction.lean)
- [ProgramRow](ProgramRow.lean)
- [Proof](Proof.lean), the index of its parts in [Proof/](Proof/)
- [RowClose](RowClose.lean)
- [SlEmbedClosure](SlEmbedClosure.lean)
- [WorkBandLinearity](WorkBandLinearity.lean)
