import FormalRV.Examples.GE2021Round.Services
import FormalRV.Examples.GE2021Round.Boundaries
import FormalRV.Examples.GE2021Round.Lifetimes
import FormalRV.Examples.GE2021Round.LowerBounds
import FormalRV.Examples.GE2021Round.SSA
import FormalRV.Examples.GE2021Round.Protocol
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism
import FormalRV.QParamSpecSys.Certificate.VerifiedResourceReindex

/-! Saved phase of the canonical certificate for the fixed distance-27 extraction leaf.
The source call remains intact. This local unit is not the complete paper program. -/
namespace FormalRV.Examples.GE2021Round.Resource
open FormalRV.System.SysProg QParamSpecSys
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false
run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "imports complete"

sys_contract_text final_source_text from "FormalRV/Examples/GE2021Round/round.sysprog"
run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "source text loaded"

theorem final_input_bound : final_source_text = resource_source_text := by rfl

#verify_clean final_input_bound

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "source text equality complete"

theorem services_exact : raw =
    source_services.block.groups.flatMap GadgetServices.CertifiedGroup.ops :=
  Materialize.expands_unique (Materialize.materialize_sound materialized).2 source_services.source

#verify_clean services_exact

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "source/service equality complete"

noncomputable def region : VerifiedResources.Certificate timing program.env supply factories
    (totals.data.eval program.env) (Materialize.asProgram ops) where
  ops := ops
  exactTrace := Materialize.flatten_asProgram ops
  supportedTrace := by decide +kernel
  factoryContracts := by decide +kernel
  ledger := ledger
  lifetime := lifetime_checked
  protocol := protocol_checked
  returned := by decide +kernel
  capacity := source_services.machine_check
    (by change raw.Perm _; rw [← services_exact]) ledger.peak
    (by decide +kernel) (by decide +kernel)

#verify_clean region

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "physical region complete"

noncomputable def execution : ScheduledResources.FileCertificate timing supply factories program where
  totals := totals
  declared := by decide +kernel
  parameterPoint := by decide +kernel
  widthsClosed := by decide +kernel
  timingDeclared := by decide +kernel
  fuel := traversal_fuel
  raw := raw
  materialized := materialized
  schedule := schedule
  orderPreserved := PrimitiveFileAdmission.identity_order _ _ _ (by rfl)
  region := VerifiedResourceReindex.reindex region
    (Materialize.asProgram (IndexedSchedule.select raw schedule.order))
    (congrArg Materialize.asProgram selected.symm)
  bounds := by decide +kernel

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "scheduled execution complete"

noncomputable def certificate : TextResourceAudit.ScheduledCertificate machineFields specFields program where
  timing := timing
  supply := supply
  factories := factories
  budget := budget
  machine := by decide +kernel
  factorySpecs := by decide +kernel
  budgetSpec := by decide +kernel
  execution := execution
  accepted := by decide +kernel

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "text resource certificate complete"

noncomputable def vm_certificate : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨certificate, ⟨source_ownership, source_services, source_completion⟩⟩

#verify_clean certificate
#verify_clean vm_certificate

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "VM source/physical certificate complete"

theorem upper : TextResourceAudit.ScheduledMatches certificate 1358 365800 := by
  decide +kernel

theorem realized : ProgramResourceBounds.SameInstructions raw region.ops := by
  change (ops.map ProgramResourceBounds.withoutStart).Perm
    (raw.map ProgramResourceBounds.withoutStart)
  rw [selected]
  exact schedule.ops_perm.map ProgramResourceBounds.withoutStart

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing program.env axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing program.env ops) time ≤
        MachineContract.capacity supply axis := VerifiedResources.services_fit region axis time

/-- Scheduling comparison for the same fixed instruction multiset; circuit rewrites and
different route partitions are outside this lower-bound class. -/
theorem within_five_percent {p : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply [] 729 p)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    100 * 365800 ≤ 105 * TextResourceAudit.completionNs timing program.env candidate.ops := by
  have minimum := (lower candidate same).2
  omega

#verify_clean upper
#verify_clean realized
#verify_clean all_services
#verify_clean within_five_percent

run_cmd do IO.FS.writeFile "compiler/_scratch/resource-review/ge2021-round-final-stage.txt" "all bounds complete"

end FormalRV.Examples.GE2021Round.Resource
