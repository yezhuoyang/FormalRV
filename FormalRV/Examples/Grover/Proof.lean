import FormalRV.Examples.Grover.Proof.AndChainRows
import FormalRV.Examples.Grover.Proof.MczRows
import FormalRV.Examples.Grover.Proof.OracleRow
import FormalRV.Examples.Grover.Proof.DiffusionRow
import FormalRV.Examples.Grover.Proof.StepRows
import FormalRV.Examples.Grover.Proof.ProgramRow

/-!
# Grover corpus rows: the `Grover.prog` gadget specs on the corpus rail

This module binds the design-corpus file `FormalRV/Examples/Grover/Grover.prog` and proves its block
rows as `specTriple` obligations on each block's own lowering. Its parts, in order:

- `AndChainRows` binds the file and proves `andChain_correct` and `andChainRev_correct`, the AND
  chain and its uncompute.
- `MczRows` proves both arms of `mcz` (`mcz_correct`, `mcz_correct_n2`) through the `ConjBy` and
  `PermAct` conjugation calculus.
- `OracleRow` proves the `groverOracle` row (`groverOracle_correct`, `groverOracle_correct_n2`),
  `mcz` under an X-mask with `grvMark`.
- `DiffusionRow` proves the `groverDiffusion` row (`groverDiffusion_correct`,
  `groverDiffusion_correct_n2`), the reflection about the zero word.
- `StepRows` binds the remaining blocks and proves `groverStep_correct` and `groverIterate_correct`
  through the `l1Update` value chain.
- `ProgramRow` proves `groverProgram_row_closed` by a zero-band release calculus over `grGadgets`.
-/
