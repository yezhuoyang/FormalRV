import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareOutcomes
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2StepCoherent
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop2.Composition.HoareLoop2Coherent
import FormalRV.Audit.Gidney2025.Semantic.Contracts.HoareRequirements
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftAdmission
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVentCancellation
import FormalRV.Audit.Gidney2025.Semantic.Validation.VentContractRegression
import FormalRV.Audit.Gidney2025.Semantic.Composition.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.Composition.BitAndValue
import FormalRV.Verifier.ProofGate
import FormalRV.Audit.Gidney2025.Semantic.Composition.ScatterBandFramed
import FormalRV.Audit.Gidney2025.Semantic.Preparation.GradientPrepFramed

/-! Retained source interfaces, lowering, geometry and label algebra.

The reviewed caller proofs that used a callee body or callee-body locality, and
their dependent semantic claims, were removed on 2026-09-25. Reconstruct the
composition through parsed pre/postconditions; see the semantic gap map.
-/

#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.step
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.loop
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_call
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
