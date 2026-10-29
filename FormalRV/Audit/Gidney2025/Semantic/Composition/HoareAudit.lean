import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareOutcomes
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Coherent
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareRequirements
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVentCancellation
import FormalRV.Audit.Gidney2025.Semantic.Validation.VentContractRegression
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.Composition.BitAndValue
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ScatterBandFramed
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrepFramed

/-!
# Proof-gate audit of the retained source interfaces

This module checks with `#verify_clean` the retained source interfaces, lowering, geometry and label
algebra of the Gidney2025 semantic proof: the parsed loop-2 step and loop (`HoareLoop2.step`,
`HoareLoop2.loop`, `Loop2Row.gLoop2_lower`), the requirement facts of `HoareRequirements`, the
preparation loops of `HoarePrepLoops`, the framed mask and gradient-preparation blocks
(`ScatterBandFramed.block`, `GradientPrepFramed.block`), the vent phase and contracts
(`SemanticProof.ventCorrectAt_phase`, `HoareVent.parsed_bound_call_correct`,
`HoareVentCancellation.parsed_cancel`) and the vent regression counterexamples. Caller proofs that use a
callee body or callee-body locality, and the semantic claims depending on them, are not part of this
audit; the composition is to be rebuilt through parsed pre/postconditions (see the semantic gap map).
-/

#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.step
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.loop
#verify_clean FormalRV.Audit.Gidney2025.Loop2Row.gLoop2_lower
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_spec_matches_existing_row
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_gadgets_match_existing_environment
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_definitions_match_existing_environment
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.qft_has_quantum_pre_and_post
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.step_initializes_two_work_rails
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.step_input_has_no_classical_initialization
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.hband
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.rotations
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.hband_rotations
#verify_clean FormalRV.Audit.Gidney2025.ScatterBandFramed.block
#verify_clean FormalRV.Audit.Gidney2025.GradientPrepFramed.block
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.ventCorrectAt_phase
#verify_clean FormalRV.Audit.Gidney2025.HoareVent.parsed_bound_call_correct
#verify_clean FormalRV.Audit.Gidney2025.HoareVentCancellation.parsed_cancel
#verify_clean FormalRV.Audit.Gidney2025.VentContractRegression.physical_counterexample
#verify_clean FormalRV.Audit.Gidney2025.VentContractRegression.identity_fails_block
