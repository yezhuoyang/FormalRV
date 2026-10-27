import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop2.Composition.HoareUnloop2Coherent

/-!
# Reverse second-loop step call module boundary

This module imports `HoareUnloop2StepCoherent` and `HoareUnloop2Coherent` and declares nothing. It contains no
caller proof that uses a callee body or callee-body locality, and none of the semantic claims that depended on
such proofs; the composition is to be rebuilt through parsed pre/postconditions.
-/
