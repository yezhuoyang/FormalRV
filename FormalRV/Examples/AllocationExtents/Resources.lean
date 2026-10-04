import FormalRV.Compile.System.Protocol.AllocationExtent
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Examples.AllocationExtents.Source
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

namespace FormalRV.Examples.AllocationExtents
open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamQEC.Syntax (Band)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Parallel
sys_certify_scheduled_resources from "FormalRV/Examples/AllocationExtents/parallel.sysprog"
end Parallel
namespace PrepareLimited
sys_certify_scheduled_resources from "FormalRV/Examples/AllocationExtents/prepare_limited.sysprog"
end PrepareLimited
namespace SlowGate
sys_certify_scheduled_resources from "FormalRV/Examples/AllocationExtents/slow_gate.sysprog"
end SlowGate

-- Intentionally retained pre-fix counterexample: resource admission alone does not prove source
-- allocation ownership. Its QEC input is invalid and the fixed compiler rejects it.
namespace Legacy
sys_certify_scheduled_resources from "FormalRV/Examples/AllocationExtents/oversized_legacy.sysprog"
end Legacy

artifact_text_def qecText from "FormalRV/Examples/AllocationExtents/parallel.qec"
artifact_text_def legacyText from "FormalRV/Examples/AllocationExtents/oversized_legacy.qec"

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines source).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText source (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

theorem legacy_source_text : ArtifactSurface.significantLines legacyText =
    (ArtifactSurface.targetLines oversizedSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound legacyText oversizedSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta legacyText
    rw [String.toList_ofList]
    decide +kernel)

def allocated : Band := ⟨.lit 0, .lit 1⟩
def neighbor : Band := ⟨.lit 10, .lit 11⟩
def oversized : Band := ⟨.lit 0, .lit 2⟩

theorem actual_source_leaves : source.body.spine =
    [.stmt (.alloc .phys allocated), .stmt (.alloc .phys neighbor),
      .stmt (.prepPlus allocated)] ∧ oversizedSource.body.spine =
    [.stmt (.alloc .phys allocated), .stmt (.alloc .phys neighbor),
      .stmt (.prepPlus oversized)] := by decide +kernel

def hKeys (ops : List SysOp) : List (Reg × Nat) :=
  (ops.filter (fun op ↦ op.kind == .gate1q 0)).flatMap
    (fun op ↦ Lifetimes.keysOf (fun _ ↦ 0) 1 op.qubits)

theorem actual_gate_footprints : hKeys Parallel.ops = [(.anc, 0)] ∧
    hKeys Legacy.ops = [(.anc, 0), (.anc, 1)] := by decide +kernel

theorem source_extent_checked : AllocationExtent.permits allocated allocated = true ∧
    AllocationExtent.permits allocated oversized = false := by decide +kernel

/-- This target is resource-admitted but its preparation crosses the source allocation. -/
theorem admitted_target_spills : TextResourceAudit.ScheduledMatches Legacy.certificate 2 1100 ∧
    (.anc, 1) ∈ hKeys Legacy.ops ∧
    (.anc, 1) ∉ siteKeysAt Legacy.program.env 1
      (SystemSites.encode .anc (.lit 0) (AllocationExtent.width allocated)) ∧
    AllocationExtent.permits allocated oversized = false := by decide +kernel

theorem parallel_exact : TextResourceAudit.ScheduledMatches Parallel.certificate 2 1100 := by
  decide +kernel

theorem bandwidth_sensitive :
    TextResourceAudit.ScheduledMatches PrepareLimited.certificate 2 2000 := by decide +kernel

theorem gate_sensitive : TextResourceAudit.ScheduledMatches SlowGate.certificate 2 1700 := by
  decide +kernel

#verify_clean source_text
#verify_clean legacy_source_text
#verify_clean actual_source_leaves
#verify_clean actual_gate_footprints
#verify_clean source_extent_checked
#verify_clean admitted_target_spills
#verify_clean parallel_exact
#verify_clean bandwidth_sensitive
#verify_clean gate_sensitive

end FormalRV.Examples.AllocationExtents
