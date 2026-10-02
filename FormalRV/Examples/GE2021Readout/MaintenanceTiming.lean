import FormalRV.Examples.GE2021Readout.MaintenanceNormalization

/-! Completion of the concrete compiled maintenance schedule, independently of the lower bound.
This reuses the local batch's completion proof for every count and caller register frame. -/
namespace FormalRV.Examples.GE2021Readout.MaintenanceTiming
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021Round Resource
set_option autoImplicit false
set_option maxRecDepth 2000
set_option maxHeartbeats 800000
set_option Elab.async false

theorem iterations (n data ancilla syndrome epoch : Nat) :
    TextResourceAudit.completionNs timing program.env
      (MaintenanceIterations.operations n data ancilla syndrome epoch) ≤ 1073400*n + epoch := by
  apply (TextResourceAudit.completion_le_iff _ _ _ _).mpr
  intro window member
  obtain ⟨op, opMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨j, index, tripMember⟩ := List.mem_flatMap.mp opMember
  obtain ⟨moved, bodyMember, rfl⟩ := List.mem_map.mp tripMember
  obtain ⟨original, leafMember, rfl⟩ := List.mem_map.mp bodyMember
  have bounded := (TextResourceAudit.completion_le_iff _ _ _ _).mp
    (MaintenanceBatch.completion 3) _ (List.mem_map.mpr ⟨original, leafMember, rfl⟩)
  change original.startAt.toNs program.env + opHoldNsAt timing program.env original.kind ≤
    1073400 at bounded
  change original.startAt.toNs program.env + (1073400*j + epoch) +
    opHoldNsAt timing program.env original.kind ≤ 1073400*n + epoch
  have earlier := List.mem_range.mp index
  omega

/-- Actual printed timestamps give this completion bound; no optimization claim is assumed. -/
theorem source (globals locals : Bindings) (offset : Nat)
    (supplied : ParameterScope.Supplies MaintenanceExpansion.scope (locals ++ globals)) :
    TextResourceAudit.completionNs timing program.env
      (MaintenanceExpansion.operations globals locals offset) ≤ offset + 19481040 := by
  rw [OperandNormalizationAdmission.completion, ← PayloadNormalization.completion,
    MaintenanceNormalization.normalized globals locals offset supplied]
  have bound := iterations 9 (MaintenanceNormalization.data (envOf (locals ++ globals)))
    (MaintenanceNormalization.ancilla (envOf (locals ++ globals)))
    (MaintenanceNormalization.syndrome (envOf (locals ++ globals))) (offset + 9820440)
  have time : 1073400*9 + (offset+9820440) = offset+19481040 := by omega
  simpa only [time] using bound

#verify_clean iterations
#verify_clean source
end FormalRV.Examples.GE2021Readout.MaintenanceTiming
