# PPM: computation by Pauli-product measurement

These are the algebraic and semantic foundations of Pauli measurements and outcome-dependent corrections. The file language itself lives in [QParamPPM](../QParamPPM/README.md).

## A small example

Measuring a Hermitian Pauli product $`P`$ uses $`M_b=(I+(-1)^bP)/2`$. Branch $`b`$ carries the unnormalized state $`M_b\rho M_b^\dagger`$, whose trace is the outcome probability.

[Semantics](Semantics/README.md) explains the state meaning; [Compiler](Compiler/README.md) connects circuit fragments to this representation.

## Source map

These links point to the current source files; theorem hypotheses and proof
status are stated there.

- [Syntax/Program.lean](Syntax/Program.lean)
- [Syntax/PauliAlgebra.lean](Syntax/PauliAlgebra.lean)
- [Syntax/Core.lean](Syntax/Core.lean)
- [Syntax/PauliSemantics.lean](Syntax/PauliSemantics.lean)
- [Semantics/ProgramSemantics.lean](Semantics/ProgramSemantics.lean)
- [Semantics/PPMOperational.lean](Semantics/PPMOperational.lean)
- [Semantics/PPMSemanticsGeneral.lean](Semantics/PPMSemanticsGeneral.lean)
- [Semantics/PPMDenote.lean](Semantics/PPMDenote.lean)
- [Semantics/LogicalState.lean](Semantics/LogicalState.lean)
- [Rules/CliffordConj.lean](Rules/CliffordConj.lean)

Related guides: [Compiler](Compiler/README.md), [Semantics](Semantics/README.md).
