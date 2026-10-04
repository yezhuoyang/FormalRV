import FormalRV.Compile.CodeBlock.CodeBlockProducer
import FormalRV.Examples.CompilerExport.GeneralCodeBlockReceipt
import FormalRV.Examples.CompilerExport.CodeRankControls

/-! Automatic rank generation on empty, redundant and non-CSS declarations. Kernel-reduced
small controls test the producer; the uniform coverage theorem handles the larger code. -/
namespace FormalRV.CompilerArtifactTests.CodeRankSearchControls

open FormalRV.Compile FormalRV.QParamQEC.Syntax
open FormalRV.Examples.CompilerExport

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def empty : CodeBlock :=
  ⟨"Empty", 0, 0, 1, [], [], [], []⟩

def repeatedZ : CodeBlock :=
  ⟨"RepeatedZ", 1, 0, 1, [.uniform .z [0], .uniform .z [0]], [], [], []⟩

theorem empty_search : (CodeRankSearch.search empty 0).isSome = true := by decide +kernel

theorem redundant_search : (CodeRankSearch.search repeatedZ 1).isSome = true := by
  decide +kernel

theorem redundant_wrong_rank : (CodeRankSearch.search repeatedZ 2).isSome = false := by
  decide +kernel

theorem five_qubit_search : (CodeRankSearch.search GeneralCodeEncoding.code 4).isSome = true := by
  apply (CodeRankSearch.search_complete _ _).mpr
  exact GeneralCodeControls.fiveQubitCertificate.witness.finrank
    GeneralCodeControls.fiveQubitCertificate.valid

theorem five_qubit_no_rank_input :
    (CodeBlockProducer.fromSeeds GeneralCodeEncoding.code 16 ![0, 31]).isOk = true := by
  unfold CodeBlockProducer.fromSeeds
  rw [GeneralCodeCompleteness.generated_from_declaration]
  exact CodeBlockProducer.withAmplitudes_complete GeneralCodeBlockControls.receipt

theorem inconsistent_still_rejected :
    ¬ Nonempty (CertifiedCodeBlock.Certificate CodeRankControls.inconsistent) := by
  rintro ⟨c⟩
  exact CodeRankControls.inconsistent_no_certificate c.rank

#verify_clean empty_search
#verify_clean redundant_search
#verify_clean redundant_wrong_rank
#verify_clean five_qubit_search
#verify_clean five_qubit_no_rank_input
#verify_clean inconsistent_still_rejected

end FormalRV.CompilerArtifactTests.CodeRankSearchControls
