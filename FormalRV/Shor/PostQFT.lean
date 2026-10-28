import FormalRV.QFT.IQFTDefinitions
import FormalRV.QFT.IQFTCircuitCorrectness
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Shor.PostQFT.PostQFTCompletion

/-!
# Post-QFT stage of the Shor correctness proof

This module imports the inverse-QFT definitions, circuit correctness and arbitrary-width recursion
(`QFT.IQFTDefinitions`, `QFT.IQFTCircuitCorrectness`, `QFT.IQFTRecursiveArbitrary`) together with
`PostQFT.PostQFTCompletion`, which proves `QPE_MMI_correct` and `Shor_correct_var` through the
LSB-first QPE pipeline. Importing it gives the whole post-QFT stage.
-/
