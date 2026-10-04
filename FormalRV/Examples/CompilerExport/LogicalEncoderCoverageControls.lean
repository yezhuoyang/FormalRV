import FormalRV.Compile.CodeBlock.LogicalEncoderComplete
import FormalRV.Examples.CompilerExport.CodeRankControls
import FormalRV.Examples.CompilerExport.GeneralCodeControls

/-! Declaration-derived coverage checks and a control distinguishing an isometry from a
complete encoder. No accepted encoder is a premise of the general existence theorems. -/
namespace FormalRV.CompilerArtifactTests.LogicalEncoderCoverageControls

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open CodeInterpretation CodeRankCertificate LogicalEncoderSearch
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def complexSigned : CodeBlock :=
  ⟨"ComplexSigned", 2, 1, 1,
    [{ negative := true, sites := [(1, .z)] }],
    [.uniform .y [0]], [{ negative := true, sites := [(0, .z)] }], []⟩

theorem complex_checked : checkCode complexSigned = true := by decide +kernel

theorem complex_consistent : SignedConsistent complexSigned := by decide +kernel

theorem complex_seed_exists :
    ∃ seed, FastEncodingCompleteness.values (zeroColumn complexSigned seed) ≠ 0 :=
  LogicalProjectorExistence.zero_column_exists complexSigned complex_checked complex_consistent

theorem complex_encoder_exists :
    ∃ seed, ExactMatrixEncoder.check (candidate complexSigned seed) = true :=
  LogicalEncoderGram.encoder_check_exists complexSigned complex_checked complex_consistent

/-- The first seed vanishes; signed preparation requires both physical bits to be one. -/
theorem complex_first_seed_zero : (candidate complexSigned 0).normSquared = 0 := by
  decide +kernel

theorem complex_later_seed_positive : 0 < (candidate complexSigned 3).normSquared := by
  decide +kernel

/-- The Y representative creates an imaginary amplitude with the correct sign. -/
theorem complex_amplitude : (candidate complexSigned 3).amplitudes 2 1 =
    (⟨0, -4⟩ : GaussianInt) := by decide +kernel

theorem complex_all_logicals (seed : Fin 4) :
    CertifiedCodeBlock.logicalCheck complexSigned (candidate complexSigned seed) = true :=
  LogicalEncoderActions.candidate_logical_check complexSigned complex_checked seed

theorem five_qubit_encoder_exists :
    ∃ seed, ExactMatrixEncoder.check (candidate fiveQubit seed) = true :=
  LogicalEncoderGram.encoder_check_exists fiveQubit five_qubit_checked (by decide +kernel)

/-- The existing mixed-Pauli sign counterexample has no nonzero quantum codespace. -/
theorem inconsistent_codespace_empty :
    ¬ ∃ v, v ≠ 0 ∧ EncodingCompleteness.Codespace CodeRankControls.inconsistent v := by
  rw [← SignedCodespaceExistence.signed_consistent_iff CodeRankControls.inconsistent
    CodeRankControls.inconsistent_old_checker_accepts]
  exact CodeRankControls.inconsistent_signed_refusal

def underfilled : CodeBlock := ⟨"Underfilled", 1, 0, 1, [], [], [], []⟩

theorem underfilled_isometry : ExactMatrixEncoder.check (candidate underfilled 0) = true := by
  decide +kernel

/-- Gram, stabilizer and logical checks alone must not be mistaken for full codespace coverage. -/
theorem underfilled_completeness_refused :
    ExactMatrixCompleteness.check underfilled (candidate underfilled 0) = false := by decide +kernel

def empty : CodeBlock := ⟨"Empty", 0, 0, 1, [], [], [], []⟩

theorem empty_encoder_exists :
    ∃ seed, ExactMatrixEncoder.check (candidate empty seed) = true :=
  LogicalEncoderGram.encoder_check_exists empty (by decide +kernel) (by decide +kernel)

def complexRank : Witness complexSigned where
  rank := 1
  basisIndex := id
  dual _ := CodeRankControls.unitVector 2 3
  coefficients _ _ := 1

theorem complex_rank :
    Module.finrank (ZMod 2) (stabilizerSpan complexSigned) + complexSigned.k = complexSigned.n := by
  rw [complexRank.finrank (by decide +kernel)]
  decide +kernel

/-- Universal coverage derives acceptance without evaluating search or supplying an encoder. -/
theorem complex_generated : (generate complexSigned).isOk = true :=
  LogicalEncoderComplete.generate_complete complexSigned complex_checked complex_consistent
    complex_rank

theorem five_qubit_generated_from_declaration : (generate fiveQubit).isOk = true :=
  LogicalEncoderComplete.generate_complete fiveQubit five_qubit_checked
    GeneralCodeControls.fiveQubitCertificate.signed_consistent
    GeneralCodeControls.fiveQubitCertificate.rank_correct

/-- Repeated rows contribute projector factors, but must not shrink the quantum dimension. -/
theorem redundant_generated : (generate CodeRankControls.redundant).isOk = true := by
  let c : CodeRankCertificate.Certificate CodeRankControls.redundant :=
    ⟨CodeRankControls.redundantWitness, CodeRankControls.redundant_accepts⟩
  exact LogicalEncoderComplete.generate_complete _ (by decide +kernel)
    c.signed_consistent c.rank_correct

private theorem rank_nil (code : CodeBlock) (hs : code.stabs = []) :
    Module.finrank (ZMod 2) (stabilizerSpan code) = 0 := by
  have hz : stabilizerSpan code = ⊥ := by
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _⟩
    have hi := i.isLt
    simp [hs] at hi
  rw [hz]
  exact finrank_bot _ _

theorem empty_generated : (generate empty).isOk = true := by
  apply LogicalEncoderComplete.generate_complete empty (by decide +kernel) (by decide +kernel)
  rw [rank_nil empty rfl]
  decide +kernel

theorem inconsistent_generation_refused :
    (generate CodeRankControls.inconsistent).isOk = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact CodeRankControls.inconsistent_signed_refusal
    ((LogicalEncoderComplete.generate_iff _).mp h).2.1

theorem underfilled_generation_refused : (generate underfilled).isOk = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hr := ((LogicalEncoderComplete.generate_iff _).mp h).2.2
  rw [rank_nil underfilled rfl] at hr
  norm_num [underfilled] at hr

#verify_clean complex_checked
#verify_clean complex_consistent
#verify_clean complex_seed_exists
#verify_clean complex_encoder_exists
#verify_clean complex_first_seed_zero
#verify_clean complex_later_seed_positive
#verify_clean complex_amplitude
#verify_clean complex_all_logicals
#verify_clean five_qubit_encoder_exists
#verify_clean inconsistent_codespace_empty
#verify_clean underfilled_isometry
#verify_clean underfilled_completeness_refused
#verify_clean empty_encoder_exists
#verify_clean complex_rank
#verify_clean complex_generated
#verify_clean five_qubit_generated_from_declaration
#verify_clean redundant_generated
#verify_clean empty_generated
#verify_clean inconsistent_generation_refused
#verify_clean underfilled_generation_refused

end FormalRV.CompilerArtifactTests.LogicalEncoderCoverageControls
