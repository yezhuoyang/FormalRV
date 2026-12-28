import FormalRV.Compile.CodeBlock.CertifiedCodeBlock
import FormalRV.Compile.Register.PlacedBlockEncoding
import FormalRV.Examples.CompilerExport.GeneralCodeCompleteness

/-! The actual five-qubit declaration through the common producer, arbitrary block counts,
arbitrary virtual layouts and entangled spectator measurement branches. -/
namespace FormalRV.CompilerArtifactTests.GeneralCodeBlockControls

open FormalRV.Compile GeneralCodeEncoding
open BlockEncoding SignedPauliMatrix ExactCodeEncoder
open scoped Matrix Kronecker

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem logical_checked : CertifiedCodeBlock.logicalCheck code witness = true := by
  decide +kernel

def receipt : CertifiedCodeBlock.Certificate code where
  checked := CodeInterpretation.five_qubit_checked
  rankWitness := GeneralCodeControls.fiveQubitWitness
  rankValid := GeneralCodeControls.fiveQubitCertificate.valid
  rankCount := by decide
  encoding := GeneralCodeCompleteness.complete
  logical := logical_checked

noncomputable abbrev block : BlockEncoding.Certificate (Fin 32) (Fin 2) := receipt.block

theorem producer_accepts :
    (CertifiedCodeBlock.fromSeeds code GeneralCodeControls.fiveQubitWitness 16 ![0, 31]).isOk =
      true := by
  unfold CertifiedCodeBlock.fromSeeds
  rw [GeneralCodeCompleteness.generated_from_declaration]
  exact receipt.accepted

/-- Normalization and codespace remain unchanged, but swapping canonical logical axes is refused. -/
def swappedAxes : FormalRV.QParamQEC.Syntax.CodeBlock :=
  { GeneralCodeEncoding.code with
    logX := GeneralCodeEncoding.code.logZ, logZ := GeneralCodeEncoding.code.logX }

theorem swapped_axes_still_valid : CodeInterpretation.checkCode swappedAxes = true := by decide

theorem swapped_axes_refused : CertifiedCodeBlock.logicalCheck swappedAxes witness = false := by
  decide +kernel


#verify_clean receipt
#verify_clean producer_accepts
#verify_clean swapped_axes_still_valid
#verify_clean swapped_axes_refused

end FormalRV.CompilerArtifactTests.GeneralCodeBlockControls
