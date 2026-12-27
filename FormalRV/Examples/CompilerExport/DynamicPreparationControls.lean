import FormalRV.Compile.Execution.Dynamic.DynamicPreparationSimulation
import FormalRV.Examples.CompilerExport.GuardedOverwriteModel

/-! Automatic cursor certificates for the actual guarded overwrite and nested-guard mutations.
The branch summaries are generated; no hand-written final cursor or guard invariant is an input. -/
namespace FormalRV.CompilerArtifactTests.DynamicPreparationControls

open FormalRV.QParamPPM FormalRV.Compile
open DynamicPreparationMatch GuardedOverwriteModel

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def source := SourceExecution.expand [] 8 ctx sourceBody

theorem actual_accepted :
    (certifyAll code GuardedOverwrite.target.mergedDecls [c0] source tree).isSome = true := by
  decide +kernel

def actualOutputs :=
  ((certifyAll code GuardedOverwrite.target.mergedDecls [c0] source tree).get actual_accepted).val

theorem actual_branch_ports :
    actualOutputs.map (fun c ↦ (c.reserved, c.addressing.ancilla 0, c.records.lookup .c 0)) =
      [(2, some ("LogicalAncilla", 1, 0), some (0, 2)),
        (2, some ("LogicalAncilla", 0, 0), some (0, 2))] := by decide +kernel

theorem actual_reservation_from_soundness :
    ∀ c ∈ actualOutputs, c.reserved = 2 := by
  have h := ((certifyAll code GuardedOverwrite.target.mergedDecls [c0] source tree).get
    actual_accepted).property.reserved 0 (by simp [c0])
  simpa only [cost_spine] using! h

def nestedBefore := c2.write true .c 1 (3, 5)
def prepY : SourceExecution.Action := .leaf ctx (.prepMagic .yState (.lit 0))
def prepT : SourceExecution.Action := .leaf ctx (.prepMagic .tState (.lit 1))
def nestedSource : SourceExecution.Action :=
  .seq (.guard ctx ⟨.lit 0, .c⟩ (.guard ctx ⟨.lit 1, .c⟩ prepY)) prepT
def nestedTarget : GuardedTargetExecution.Action :=
  .seq (.guard [(0, 2)] (.guard [(3, 5)] (.atom (.preparation .yState "LogicalAncilla" (1, 2)))))
    (.atom (.preparation .tState "LogicalAncilla" (2, 3)))

theorem nested_accepted :
    (certifyAll code [] [nestedBefore] nestedSource nestedTarget).isSome = true := by decide +kernel

def nestedOutputs :=
  ((certifyAll code [] [nestedBefore] nestedSource nestedTarget).get nested_accepted).val

/-- Both skipped paths still reserve the inner delivery before the unconditional continuation. -/
theorem nested_branch_ports :
    nestedOutputs.map (fun c ↦ (c.reserved, c.addressing.ancilla 0, c.addressing.ancilla 1)) =
      [(3, some ("LogicalAncilla", 1, 0), some ("LogicalAncilla", 2, 0)),
        (3, some ("LogicalAncilla", 0, 0), some ("LogicalAncilla", 2, 0)),
        (3, some ("LogicalAncilla", 0, 0), some ("LogicalAncilla", 2, 0))] := by decide +kernel

def guardSource : SourceExecution.Action := .guard ctx ⟨.lit 0, .c⟩ prepY
def guardTarget : GuardedTargetExecution.Action :=
  .guard [(0, 2)] (.atom (.preparation .yState "LogicalAncilla" (1, 2)))
def zSource : SourceExecution.Action := .leaf ctx (.frameP [⟨.lit 0, .z, .anc⟩])

/-- A continuation cannot assume that conditional preparation always installed the new port. -/
theorem taken_only_port_refused :
    (certifyAll code [] [c2] (.seq guardSource zSource)
      (.seq guardTarget (.atom (.frame [("LogicalAncilla", 1, 0, .z)])))).isSome = false := by
  decide +kernel

theorem skipped_only_port_refused :
    (certifyAll code [] [c2] (.seq guardSource zSource)
      (.seq guardTarget (.atom (.frame [("LogicalAncilla", 0, 0, .z)])))).isSome = false := by
  decide +kernel

theorem stale_guard_selector_refused :
    (certifyAll code [] [c2.write true .c 0 (3, 5)] guardSource guardTarget).isSome = false := by
  decide +kernel

theorem missing_guard_selector_refused :
    (certifyAll code [] [c1] guardSource guardTarget).isSome = false := by decide +kernel

theorem wrong_reserved_band_refused :
    (certifyAll code [] [c2] guardSource
      (.guard [(0, 2)] (.atom (.preparation .yState "LogicalAncilla" (0, 1))))).isSome = false := by
  decide +kernel

theorem wrong_species_refused :
    (certifyAll code [] [c2] guardSource
      (.guard [(0, 2)] (.atom (.preparation .tState "LogicalAncilla" (1, 2))))).isSome = false := by
  decide +kernel

theorem erased_body_refused :
    (certifyAll code [] [c2] guardSource (.guard [(0, 2)] .skip)).isSome = false := by
  decide +kernel

theorem extra_target_refused :
    (certifyAll code [] [c2] guardSource
      (.seq guardTarget (.atom (.frame [])))).isSome = false := by
  decide +kernel

#verify_clean actual_accepted
#verify_clean actual_branch_ports
#verify_clean actual_reservation_from_soundness
#verify_clean nested_accepted
#verify_clean nested_branch_ports
#verify_clean taken_only_port_refused
#verify_clean skipped_only_port_refused
#verify_clean stale_guard_selector_refused
#verify_clean missing_guard_selector_refused
#verify_clean wrong_reserved_band_refused
#verify_clean wrong_species_refused
#verify_clean erased_body_refused
#verify_clean extra_target_refused

end FormalRV.CompilerArtifactTests.DynamicPreparationControls
