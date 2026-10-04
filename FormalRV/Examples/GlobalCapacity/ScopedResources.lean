import FormalRV.Examples.GlobalCapacity.Repaired
import FormalRV.Compile.NativePlan.QecPhysicalCapacity

/-! Actual repaired source through scope admission, native-plan admission and allocation.
This is the original `Captured.qppm` at its declared n=3 environment. It does not include
private service overhead or claim universal acceptance of every parameter valuation. -/
namespace FormalRV.Examples.GlobalCapacity.ScopedResources
open FormalRV.Compile Repaired

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def environment : TranslationValidation.Environment := { vars := [("n", 3)] }

theorem admitted :
    (NativeResourceAudit.certify normalizedSource target environment 1000 100).isOk = true := by
  decide +kernel

noncomputable def certificate : NativeScopedArtifact.ArtifactCertificate
    actualSource actualTarget source normalizedSource target plans environment 1000 100 :=
  ⟨data_files_checked, NativeResourceAudit.ofAccepted admitted⟩

theorem physical_checked :
    DynamicFileScope.checkBands (QecPhysicalCapacity.reservedQubits certificate.allocation)
      (QecPhysicalCapacity.physicalBands certificate.allocation) = true :=
  QecPhysicalCapacity.physical_checked _

theorem reserved_qubits : QecPhysicalCapacity.reservedQubits certificate.allocation = 46 := by
  decide +kernel

theorem changed_global_width_refused : SourceFormalRenaming.checkFile source
    { normalizedSource with progQubits := some (.lit 0) } = false := by decide +kernel

theorem dropped_gadget_refused : SourceFormalRenaming.checkFile source
    { normalizedSource with gadgets := [] } = false := by decide +kernel

theorem dropped_instruction_refused : SourceFormalRenaming.checkFile source
    { normalizedSource with gadgets :=
        normalizedSource.gadgets.map (fun g ↦ { g with body := .nop }) } = false := by
  decide +kernel

#verify_clean admitted
#verify_clean certificate
#verify_clean physical_checked
#verify_clean reserved_qubits
#verify_clean changed_global_width_refused
#verify_clean dropped_gadget_refused
#verify_clean dropped_instruction_refused
end FormalRV.Examples.GlobalCapacity.ScopedResources
