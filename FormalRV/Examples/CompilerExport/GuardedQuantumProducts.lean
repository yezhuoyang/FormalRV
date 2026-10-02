import FormalRV.Examples.CompilerExport.GuardedQuantumModel

/-! Canonical source Pauli words and the actual declared Surface1 virtual block interpretation
agree for both measurements in the emitted guarded preparation fixture. -/

namespace FormalRV.CompilerArtifactTests.GuardedCanonicalProducts

open FormalRV.QParamPPM FormalRV.QParamQEC.Syntax FormalRV.Compile
open TranslationValidation GuardedQuantumModel

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option Elab.async false

def dataFactor (kind : FormalRV.PPM.Prog.PKind) : GroundFactor := ("LogicData", 0, 0, kind)
def ancFactor (kind : FormalRV.PPM.Prog.PKind) : GroundFactor := ("LogicalAncilla", 1, 0, kind)

theorem source_words_data (kind : FormalRV.PPM.Prog.PKind) :
    CanonicalSourceExecution.sourceWords 1 3 (CheckedExecution.sourceContext {})
      [⟨.lit 0, kind, .q⟩] = some [(kind, 0)] := by
  cases kind <;> decide +kernel

theorem source_words_anc (kind : FormalRV.PPM.Prog.PKind) :
    CanonicalSourceExecution.sourceWords 1 3 (CheckedExecution.sourceContext {})
      [⟨.lit 1, kind, .anc⟩] = some [(kind, 2)] := by
  cases kind <;> decide +kernel

theorem addressed_data (kind : FormalRV.PPM.Prog.PKind) :
    AddressedPauliMatrix.addressedFactor code 3 place (dataFactor kind) =
      some (ExactCodeEncoder.logicalWord 3 kind 0) := by
  cases kind <;> decide +kernel

theorem addressed_anc (kind : FormalRV.PPM.Prog.PKind) :
    AddressedPauliMatrix.addressedFactor code 3 place (ancFactor kind) =
      some (ExactCodeEncoder.logicalWord 3 kind 2) := by
  cases kind <;> decide +kernel

theorem canonical_data_product (kind : FormalRV.PPM.Prog.PKind) :
    (CanonicalPreparation.model 1 3).product (CheckedExecution.sourceContext {})
      [⟨.lit 0, kind, .q⟩] =
        (AddressedExecution.model 3 place).product code [dataFactor kind] := by
  simp only [CanonicalPreparation.model, source_words_data, Option.map_some, Option.getD_some,
    CanonicalSourceExecution.product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, OperatorModel.product, List.foldl_cons, List.foldl_nil, AddressedExecution.model,
    addressed_data, Option.map_some, Option.getD_some, one_mul]

theorem canonical_anc_product (kind : FormalRV.PPM.Prog.PKind) :
    (CanonicalPreparation.model 1 3).product (CheckedExecution.sourceContext {})
      [⟨.lit 1, kind, .anc⟩] =
        (AddressedExecution.model 3 place).product code [ancFactor kind] := by
  simp only [CanonicalPreparation.model, source_words_anc, Option.map_some, Option.getD_some,
    CanonicalSourceExecution.product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, OperatorModel.product, List.foldl_cons, List.foldl_nil, AddressedExecution.model,
    addressed_anc, Option.map_some, Option.getD_some, one_mul]

theorem data_checked :
    AddressedExecution.checkAction code 3 place inventory [dataFactor .z] = true := by
  decide +kernel

theorem anc_checked :
    AddressedExecution.checkAction code 3 place inventory [ancFactor .z] = true := by
  decide +kernel

theorem ground_data (kind : FormalRV.PPM.Prog.PKind) :
    ExecutionMatch.groundSource code addressing (CheckedExecution.sourceContext {})
      [⟨.lit 0, kind, .q⟩] = some [dataFactor kind] := by
  cases kind <;> decide +kernel

theorem ground_anc (kind : FormalRV.PPM.Prog.PKind) :
    ExecutionMatch.groundSource code addressing (CheckedExecution.sourceContext {})
      [⟨.lit 1, kind, .anc⟩] = some [ancFactor kind] := by
  cases kind <;> decide +kernel

theorem canonical_data_leaf (destination : CSite) :
    CanonicalPreparation.sourceLeaf 1 3 (CheckedExecution.sourceContext {})
      (.measP [⟨.lit 0, .z, .q⟩] destination) =
        ExecutionLaws.sourceLeaf (AddressedExecution.model 3 place) code addressing
          (CheckedExecution.sourceContext {}) (.measP [⟨.lit 0, .z, .q⟩] destination) := by
  have h := canonical_data_product .z
  simp only [CanonicalPreparation.model, source_words_data, Option.map_some, Option.getD_some] at h
  funext state
  simp only [CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
    ExecutionLaws.sourceLeaf, source_words_data, ground_data, h]

theorem canonical_anc_leaf (destination : CSite) :
    CanonicalPreparation.sourceLeaf 1 3 (CheckedExecution.sourceContext {})
      (.measP [⟨.lit 1, .z, .anc⟩] destination) =
        ExecutionLaws.sourceLeaf (AddressedExecution.model 3 place) code addressing
          (CheckedExecution.sourceContext {}) (.measP [⟨.lit 1, .z, .anc⟩] destination) := by
  have h := canonical_anc_product .z
  simp only [CanonicalPreparation.model, source_words_anc, Option.map_some, Option.getD_some] at h
  funext state
  simp only [CanonicalPreparation.sourceLeaf, CanonicalSourceExecution.sourceLeaf,
    ExecutionLaws.sourceLeaf, source_words_anc, ground_anc, h]

theorem first_measurement_checked :
    AddressedExecution.checkExecutionAction code 3 place inventory firstMeasurement = true := by
  decide +kernel

theorem last_measurement_checked :
    AddressedExecution.checkExecutionAction code 3 place inventory lastMeasurement = true := by
  decide +kernel

#verify_clean source_words_data
#verify_clean source_words_anc
#verify_clean addressed_data
#verify_clean addressed_anc
#verify_clean canonical_data_product
#verify_clean canonical_anc_product
#verify_clean data_checked
#verify_clean anc_checked
#verify_clean ground_data
#verify_clean ground_anc
#verify_clean canonical_data_leaf
#verify_clean canonical_anc_leaf
#verify_clean first_measurement_checked
#verify_clean last_measurement_checked

end FormalRV.CompilerArtifactTests.GuardedCanonicalProducts

