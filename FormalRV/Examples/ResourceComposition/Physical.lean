import FormalRV.Compile.QecPhysicalCapacity
import FormalRV.Examples.ResourceComposition.Audit
import FormalRV.Examples.ResourceComposition.MultiLogical
import FormalRV.Examples.ResourceComposition.TableFile

/-! Physical storage consequences for actual native QEC artifacts. These include the
explicit QEC workspaces, but make no claim about extra implementation-private factory
storage, idle maintenance or the peak lifetime count of a later system program. -/
namespace FormalRV.Examples.ResourceComposition.Physical
open FormalRV.Compile NativeResourceAudit QecPhysicalCapacity
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem loop_reserved_qubits : reservedQubits Audit.loopCertificate.allocation = 235 := by
  decide +kernel

theorem loop_physical_bands :
    DynamicFileScope.checkBands 235 (physicalBands Audit.loopCertificate.allocation) = true := by
  rw [← loop_reserved_qubits]
  exact physical_checked _

theorem multi_logical_accepted :
    (certify MultiLogical.source MultiLogical.target {} 5 0).isOk = true := by decide +kernel

noncomputable def multiLogicalCertificate :
    ArtifactCertificate MultiLogical.actualSource MultiLogical.actualTarget
      MultiLogical.source MultiLogical.target MultiLogical.plans {} 5 0 :=
  ⟨MultiLogical.data_files_checked, ofAccepted multi_logical_accepted⟩

/-- LP2 packs the three data logicals into two blocks. The three CCZ output ports each
occupy a full block, including each block's unused logical subsystem. -/
theorem multi_logical_units :
    let c := multiLogicalCertificate.allocation
    c.header.code.n = 6 ∧ c.header.code.k = 2 ∧
      dataBlocks c.header = 2 ∧ dataQubits c.header = 12 ∧
      c.header.logicalAncillas = 3 ∧ encodedQubits c.header = 18 ∧
      reservedQubits c = 30 := by decide +kernel

theorem multi_logical_physical_bands :
    DynamicFileScope.checkBands 30 (physicalBands multiLogicalCertificate.allocation) = true := by
  have total : reservedQubits multiLogicalCertificate.allocation = 30 := by decide +kernel
  rw [← total]
  exact physical_checked _

/-- Incorrectly packing CCZ's three delivery blocks into two code blocks loses six qubits. -/
theorem packing_magic_as_data_refused :
    DynamicFileScope.checkBands 24 (physicalBands multiLogicalCertificate.allocation) = false := by
  decide +kernel

theorem table_spike_reserved_qubits :
    reservedQubits (TableFile.certificate 3 TableFile.spikeTables 0).allocation = 36 := by
  decide +kernel

theorem table_spike_physical_bands :
    DynamicFileScope.checkBands 36
      (physicalBands (TableFile.certificate 3 TableFile.spikeTables 0).allocation) = true := by
  rw [← table_spike_reserved_qubits]
  exact physical_checked _

#verify_clean loop_reserved_qubits
#verify_clean loop_physical_bands
#verify_clean multi_logical_accepted
#verify_clean multiLogicalCertificate
#verify_clean multi_logical_units
#verify_clean multi_logical_physical_bands
#verify_clean packing_magic_as_data_refused
#verify_clean table_spike_reserved_qubits
#verify_clean table_spike_physical_bands
end FormalRV.Examples.ResourceComposition.Physical
