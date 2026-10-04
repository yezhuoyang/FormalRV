import FormalRV.Examples.GE2021Readout.ReadoutExecution
import FormalRV.QParamSpecSys.Normalization.StaticResourceContract

/-! Reuse each leaf's physical instruction/factory contract through loops and caller frames.
No support checker traverses the expanded readout. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutStatic
open FormalRV.System.SysProg QParamSpecSys GE2021Round Resource StaticResourceContract
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem surgery (round : Nat) : Valid Input.timing program.env []
    (SurgeryLeaf.operations round) := by
  simp [Valid, SurgeryLeaf.operations, SurgeryLeaf.op, SurgeryLeaf.anc, SurgeryLeaf.data,
    SurgeryLeaf.dataRange, SurgeryLeaf.measure, VerifiedResources.supported,
    VerifiedResources.factoryFits, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    nexpr_eval, List.range_succ]

theorem repeated (n : Nat) : Valid Input.timing program.env [] (Repetition.operations n) :=
  iterations _ n (fun i _ ↦ ⟨(RepetitionServices.call_static i).1,
    (RepetitionServices.call_static i).2.1⟩)

theorem base_prefix : Valid Input.timing program.env [] CallerPrefixNormalization.physical := by
  apply append
  · unfold Valid
    decide +kernel
  · apply append
    · exact shift (iterations _ 27 (fun i _ ↦ shift (surgery i) _)) _
    · exact shift (relocate (repeated 27) _ _) _

theorem maintenance (n data ancilla syndrome epoch : Nat) :
    Valid Input.timing program.env []
      (MaintenanceIterations.operations n data ancilla syndrome epoch) :=
  iterations _ n (fun _ _ ↦ shift (relocate (MaintenanceBatch.supported 3) _ _) _)

theorem caller_prefix (i : Nat) : Valid Input.timing program.env []
    (CallerPrefixNormalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) :=
  normalized (CallerPrefixNormalization.normalized _ _ _
    (ReadoutLower.root_iteration_scope i)) (shift (relocate base_prefix _ _) _)

theorem caller_maintenance (i : Nat) (legal : i < 3) : Valid Input.timing program.env []
    (CallerSource.maintenanceOps Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) := by
  rw [CallerMaintenanceGeometry.source_pair i legal]
  exact append (normalized (CallerMaintenanceGeometry.normalized _ _ _) (maintenance _ _ _ _ _))
    (normalized (CallerMaintenanceGeometry.normalized _ _ _) (maintenance _ _ _ _ _))

theorem finalization (i : Nat) (legal : i < 3) : Valid Input.timing program.env []
    (CallerFinalization.operations Input.program.witness (ReadoutServices.locals i)
      (ReadoutServices.epoch i)) := by
  apply normalized (CallerFinalizationGeometry.normalized i legal)
  unfold Valid
  interval_cases i <;> decide +kernel

theorem root : Valid Input.timing program.env [] ReadoutAssembly.rootOps := by
  rw [ReadoutExecution.root_operations]
  apply iterations
  intro i legal
  change Valid _ _ _ (ReadoutAssembly.iterationOps _ _ _)
  rw [CallerClosedIteration.source_pair i]
  exact append (append (caller_prefix i) (caller_maintenance i legal)) (finalization i legal)

#verify_clean surgery
#verify_clean repeated
#verify_clean base_prefix
#verify_clean maintenance
#verify_clean caller_prefix
#verify_clean caller_maintenance
#verify_clean finalization
#verify_clean root
end FormalRV.Examples.GE2021Readout.ReadoutStatic
