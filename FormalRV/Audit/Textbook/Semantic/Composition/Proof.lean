import FormalRV.Audit.Textbook.Semantic.Composition.Proof.BindingsAndFirstRows
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.AdderRow
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ChainRows
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.PrepAndCondAdd
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.CompareRows
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.SwapRows
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ModularAdder
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ModMulRows
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.GateArrow
import FormalRV.Audit.Textbook.Semantic.Composition.Proof.PhaseRegisterRows

/-!
# Textbook Shor: `Shor.prog` bound to Lean, and its basis rows

This module binds `Shor.prog` to Lean and proves the state columns of its spec blocks. It reads the
program half as `prog_env shGadgets` (25 gadgets, `shGadgets_count`) and the `define` table as `shDefs`,
parses the 26 spec blocks (`shShorReq`, `shModMulMCPReq`, `shCAddModNReq`, `shAdderReq` and the rest) with
`rfl` presence pins, and proves the basis rows through the corpus rail (`BasisRail`) and the verified
Cuccaro and modular-multiplication arithmetic, together with the Σ row `shNparH_correct`, the
measure-and-release row `measurePhase_correct` and the inverse-QFT row `shQftInv_correct`. Shor's
`resource` line is not ported; this module binds the state columns only. The chained rows in
`ChainAdder` through `ChainShor`, and `ProgramRow`, build on it. The general lemmas it uses are in the
library: the Cuccaro band and chain facts in `Arithmetic/Corpus/CorpusArithCuccaroRail`, the phases
and bit reversal in `QParamSpec/Basis/Readout/QftPhases` and the inverse-QFT ladder in
`QParamSpec/Basis/Readout/IQFTLadder`.

## Parts

- `BindingsAndFirstRows` (§1–§5): the program and spec halves, the pins, and the rows `swapW`,
  `qubitSwap`, `MAJ`, `UMA` and `MAJinv`.
- `AdderRow` (§N–§N.3): the arithmetic layer on the rail, the chain lowerings and the `adder` row.
- `ChainRows` (§N.4–§N.9): the `define` chains and the `majChain`, `umaChainRev` and `majChainInv`
  rows.
- `PrepAndCondAdd` (§N.10–§N.13): `prepConst`, `prepMasked`, and the lowering and pins of `condAdd`.
- `CompareRows` (§N.14–§N.16): the `condSub` pins, `compareConst` and `ctrlCompare`.
- `SwapRows` (§N.17–§N.19): `revRegSwap`, `encodeAdapter` and `swapAccMult`.
- `ModularAdder` (§N.20–§N.27): the `cAddModN` parse, arithmetic and pins, and the bridge to
  `Arithmetic/ModMult`.
- `ModMulRows` (§N.28–§N.33): the `modMulConst` and `modMulInPlace` rows.
- `GateArrow` (§N.34): the `Gate`-arrow tower, the `modMulMCP` channel and row.
- `PhaseRegisterRows`: the `nparH`, `measurePhase` and `qftInv` rows.

## Unbound names in gadget bodies

`GExpr.eval` reads an unbound variable as `0`, and `checkFile` scopes `define` bodies and `spec requires`
but not gadget bodies, so a gadget body that names an unbound variable elaborates silently at `0`. The
arithmetic gadgets therefore pass their parameters `base` and `cst` by name, never the space tags `q` and
`c`.
-/
