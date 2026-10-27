import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Composition.HoareLoop4WholeTailRows
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4FirstReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4ConditionalGraphRows

/-!
# Whole-step graph-readout module boundary of the fourth step

This module imports `HoareLoop4WholeTailRows`, `HoareLoop4FirstReadoutGraph` and
`HoareLoop4ConditionalGraphRows` and declares nothing; it keeps the whole-step graph-readout module boundary.
It contains no proof that uses callee-body locality, and none of the claims that depended on such proofs; it
does not prove the whole-parent composition.
-/
