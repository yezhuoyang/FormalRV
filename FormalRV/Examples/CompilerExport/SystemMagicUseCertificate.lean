import FormalRV.Compile.System.Protocol.SystemMagicProvenance
import FormalRV.Examples.CompilerExport.SystemMagicPreparationCertificate

/-!
Typed delivery and explicit disposal on the same actual 06 operations and resource certificate.
The factory workspace return preserves the delivered token; returning the output retires it.
There is no injection claim in this fixture and no new allocation or resource calculation here.
The separate QEC preparation witness binds the exported source pair to this physical producer.
-/

namespace FormalRV.Examples.CompilerExport.SystemMagicUseCertificate

open FormalRV.QParamSpecSys
open FormalRV.Compile

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev timing := SystemResourceCertificate.timing
abbrev env := SystemResourceCertificate.env
abbrev ops := SystemResourceCertificate.ops

def producerIndex : Nat := SystemMagicSource.prefixOperationCount + 1
def producer := ops[producerIndex]'(by decide +kernel)

def token : MagicUse.Token :=
  SystemMagicProvenance.token timing SystemMagicPreparationCertificate.witness

def stateAfter (count : Nat) : MagicUse.State :=
  (MagicUse.run timing env ops [] (ops.take count) {}).getD {}

theorem actual_delivery : producerIndex = 62 ∧ token.readyAt = 443 ∧
    token.port = (List.range 9).map (fun i ↦ (.anc, 8 + i)) := by decide +kernel

theorem actual_prefix_runs : ∀ count ∈ [63, 64, 65],
    MagicUse.run timing env ops [] (ops.take count) {} = some (stateAfter count) := by
  decide +kernel

theorem workspace_return_preserves_token :
    (stateAfter 63).available = [token] ∧ (stateAfter 64).available = [token] := by
  decide +kernel

theorem output_return_retires_token :
    (stateAfter 65).available = [] ∧ (stateAfter 65).reserved = [] ∧
      (stateAfter 65).completed = [] := by decide +kernel

theorem actual_closed_check :
    MagicUse.check timing env ops [] = some (stateAfter 65) := by decide +kernel

theorem actual_source_origin : MagicUse.origin timing env ops token = true :=
  SystemMagicProvenance.token_origin timing SystemMagicPreparationCertificate.witness

theorem actual_source_mints : MagicUse.mint timing env producerIndex
    SystemMagicPreparationCertificate.witness.delivery = some [token] :=
  SystemMagicProvenance.mint_token timing SystemMagicPreparationCertificate.witness

theorem actual_source_factory_checked : VerifiedResources.factoryFits timing env
    SystemResourceCertificate.factories SystemMagicPreparationCertificate.witness.delivery = true :=
  SystemMagicProvenance.factory_checked timing SystemResourceCertificate.supply
    SystemResourceCertificate.factories 9 SystemResourceCertificate.emitted.body
    SystemResourceCertificate.certificate SystemMagicPreparationCertificate.witness

/-- Provenance and resource ownership share the original parsed trace by construction. -/
def certificate : MagicUse.ResourceCertificate timing env SystemResourceCertificate.supply
    SystemResourceCertificate.factories 9 SystemResourceCertificate.emitted.body [] where
  resources := SystemResourceCertificate.certificate
  provenance := (MagicUse.certify timing env ops []).get (by decide +kernel)

theorem same_resource_certificate : certificate.resources =
    SystemResourceCertificate.certificate := rfl

theorem same_closed_result : certificate.provenance.final = stateAfter 65 := by decide +kernel

#verify_clean actual_delivery
#verify_clean actual_prefix_runs
#verify_clean workspace_return_preserves_token
#verify_clean output_return_retires_token
#verify_clean actual_closed_check
#verify_clean actual_source_origin
#verify_clean actual_source_mints
#verify_clean actual_source_factory_checked
#verify_clean same_resource_certificate
#verify_clean same_closed_result

end FormalRV.Examples.CompilerExport.SystemMagicUseCertificate
