import FormalRV.QParamSpec.Hoare.Cells
import FormalRV.QParamSpec.Hoare.Physical
import FormalRV.QParamSpec.Hoare.Frame.UnitaryFrame
import FormalRV.QParamSpec.Hoare.Semantic
import FormalRV.QParamSpec.Hoare.Readout.Outcomes
import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Hoare.PairSupport
import FormalRV.QParamSpec.Hoare.PreparedComposition
import FormalRV.Verifier.ProofGate

/-!
# Trust checks for the canonical Hoare interface

These checks inspect proof dependencies for nonstandard axioms. They do not replace the
source-specific proofs or imply that a paper's complete outcome has been proved.
-/

#verify_clean FormalRV.QParamSpec.Hoare.Triple.skip
#verify_clean FormalRV.QParamSpec.Hoare.Triple.seq
#verify_clean FormalRV.QParamSpec.Hoare.Triple.conseq
#verify_clean FormalRV.QParamSpec.Hoare.Triple.of_eval_eq
#verify_clean FormalRV.QParamSpec.Hoare.Triple.exactState
#verify_clean FormalRV.QParamSpec.Hoare.Triple.frame
#verify_clean FormalRV.QParamSpec.Hoare.Triple.existsPre
#verify_clean FormalRV.QParamSpec.Hoare.Triple.forallPost
#verify_clean FormalRV.QParamSpec.Hoare.Triple.range
#verify_clean FormalRV.QParamSpec.Hoare.Triple.forRange
#verify_clean FormalRV.QParamSpec.Hoare.InvariantTriple.seq
#verify_clean FormalRV.QParamSpec.Hoare.cellStep_iff_triple
#verify_clean FormalRV.QParamSpec.Hoare.zeroRange_cell_bound
#verify_clean FormalRV.QParamSpec.Hoare.blockAt_of_cellStep
#verify_clean FormalRV.QParamSpec.Hoare.blockAt_of_basis_meets
#verify_clean FormalRV.QParamSpec.Hoare.block_of_basis_specTriple
#verify_clean FormalRV.QParamSpec.Hoare.cellsProj_commutes_fresh
#verify_clean FormalRV.QParamSpec.Hoare.frame_embedU
#verify_clean FormalRV.QParamSpec.Hoare.preparedAt_iff_runPost
#verify_clean FormalRV.QParamSpec.Hoare.preparedAt_of_specTriple
#verify_clean FormalRV.QParamSpec.Hoare.preparedAt_of_blockAt
#verify_clean FormalRV.QParamSpec.Hoare.semanticAt_of_comOK
#verify_clean FormalRV.QParamSpec.Hoare.SemanticAt.quantum
#verify_clean FormalRV.QParamSpec.Hoare.SemanticAt.outcomes
#verify_clean FormalRV.QParamSpec.Hoare.validState_preserved
#verify_clean FormalRV.QParamSpec.Hoare.validState_ne_zero
#verify_clean FormalRV.QParamSpec.Hoare.invariantTriple_of_comOK
#verify_clean FormalRV.QParamSpec.Hoare.output_ne_zero
#verify_clean FormalRV.QParamSpec.Hoare.bandReadsProb_nonneg
#verify_clean FormalRV.QParamSpec.Hoare.eventReads_nonneg
#verify_clean FormalRV.QParamSpec.Hoare.rowOutputState_posSemidef
#verify_clean FormalRV.QParamSpec.Hoare.rowOutput_eventReads_nonneg
#verify_clean FormalRV.QParamSpec.Hoare.outcomes_of_goodMass
#verify_clean FormalRV.QParamSpec.Hoare.preparedOutcomes_of_goodMass
