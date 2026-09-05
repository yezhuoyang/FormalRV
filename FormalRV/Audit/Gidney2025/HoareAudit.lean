import FormalRV.Audit.Gidney2025.HoareOutcomes
import FormalRV.Audit.Gidney2025.HoareLoop2
import FormalRV.Audit.Gidney2025.HoareRequirements
import FormalRV.Audit.Gidney2025.Semantic.ScatterBand
import FormalRV.Audit.Gidney2025.Semantic.GradientPrep
import FormalRV.Audit.Gidney2025.Semantic.VentCorrect
import FormalRV.Verifier.ProofGate

/-! Hard axiom checks for the Gidney loops, prepared leaf contracts, and source pins. -/

#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.step
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.loop
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_call
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_prepared_contract
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_spec_matches_existing_row
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_gadgets_match_existing_environment
#verify_clean FormalRV.Audit.Gidney2025.HoareLoop2.parsed_definitions_match_existing_environment
#verify_clean FormalRV.Audit.Gidney2025.Loop2StepRow.gLoop2Step_correct
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.qft_has_no_quantum_post
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.qft_block_requires_empty_input
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.step_initializes_two_work_rails
#verify_clean FormalRV.Audit.Gidney2025.HoareRequirements.step_input_has_no_classical_initialization
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.hband
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.rotations
#verify_clean FormalRV.Audit.Gidney2025.HoarePrepLoops.hband_rotations
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.scatterBand_prepared_parsedCall
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.gGradientPrep_prepared_parsedCall
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.ventCorrectAt_prepared_parsedCall
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.vcChain_pure
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.vc_assumes_names_only_target
#verify_clean FormalRV.Audit.Gidney2025.SemanticProof.ventCorrectAt_phase
