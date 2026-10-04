import FormalRV.QParamSpecSys.CallExecution.AutomaticSourceExecution
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.SourceAssembly.ComposedSourceResources

/-! Actual text admission without invoking the whole-program lifetime/protocol checker.
Every protocol input is inferred from preceding outputs, including cross-call decoded records.
-/
namespace FormalRV.Examples.MixedSystemCalls.AutomaticInterfaces
open FormalRV.System.SysProg QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_def program from "FormalRV/Examples/MixedSystemCalls/classical_loop.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/MixedSystemCalls/classical_loop.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/MixedSystemCalls/classical_loop.sysprog"
def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
def factories := [0, 1].filterMap (AuthoredResourceSpec.readFactory specFields)
def source := (SourceServices.certify 4096 timing (VerifiedResources.factoryDemand factories)
  specFields supply program).get (by decide +kernel)
def events := CallPlanAssembly.sourceEvents source
def scheduled := events.flatMap CallPlanAssembly.Event.ops
def physical := (CallPlanAssembly.assembleSource source).get (by decide +kernel)
def protocol := (SourceProtocolInterfaces.assemble events (Protocol.initial [])).get
  (by decide +kernel)

theorem inferred_chunks : (SourceProtocolInterfaces.chunks events).map
    (fun chunk ↦ chunk.2.length) = [2, 1, 1, 2, 1, 1, 2, 1, 1] := by decide +kernel

theorem actual_decoded_returns : protocol.after.records.map (fun r ↦ (r.key.2, r.decodedAt)) =
    [(0, some 3000), (1, some 6150), (2, some 9300)] := by decide +kernel

theorem resource_certificate :
    ∃ result : VerifiedResources.Certificate timing program.env supply factories 1
      (Materialize.asProgram scheduled), result.ledger.peak ≤ 1 :=
  AutomaticSourceExecution.verified source physical protocol
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def source_completion : SourceCompletion.Certificate timing specFields program 9450 :=
  ⟨4096, by decide +kernel⟩

theorem all_returns_finish {finish : Nat}
    (event : SourceCompletion.Event timing program.gadgets program.witness [] 0 program.body finish) :
    finish ≤ 9450 := source_completion.all_events_finish event

theorem concrete_completion : TextResourceAudit.completionNs timing program.env scheduled = 9450 :=
  by decide +kernel

/-- The final object is the existing whole-file certificate, including machine/header agreement,
declaration bounds, named ordering, completion, and opaque-call ownership. -/
theorem complete_file_certificate :
    Nonempty (ComposedSourceResources.Certificate machineFields specFields program) := by
  obtain ⟨region, peak⟩ := resource_certificate
  have exactOps : region.ops = scheduled := by
    have h := region.exactTrace
    rw [Materialize.flatten_asProgram] at h
    exact (Option.some.inj h).symm
  let order : IndexedSchedule.Witness program.env scheduled :=
    ⟨List.finRange scheduled.length, List.Perm.refl _, by decide +kernel⟩
  have selected : IndexedSchedule.select scheduled order.order = scheduled := by
    exact List.map_get_finRange scheduled
  let execution : ScheduledResources.FileCertificate timing supply factories program := {
    totals := source.totals
    declared := source.totalsBound
    parameterPoint := by decide +kernel
    widthsClosed := by decide +kernel
    timingDeclared := by decide +kernel
    fuel := 4096
    raw := scheduled
    materialized := by decide +kernel
    schedule := order
    orderPreserved := by decide +kernel
    region := selected.symm ▸ region
    bounds := by decide +kernel }
  let resource : TextResourceAudit.ScheduledCertificate machineFields specFields program := {
    timing := timing
    supply := supply
    factories := factories
    budget := source.budget
    machine := by decide +kernel
    factorySpecs := by decide +kernel
    budgetSpec := source.budgetBound
    execution := execution
    accepted := by
      change source.budget.check (selected.symm ▸ region) = true
      have checked : source.budget.check region = true := by
        simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨peak, ?_⟩
        rw [exactOps]
        decide +kernel
      simpa using checked }
  exact ⟨⟨resource, source_completion,
    (SourceOwnership.certify 4096 timing program).get (by decide +kernel), source⟩⟩

theorem missing_input_rejected :
    (ProtocolInterfaces.assemble timing program.env
      [scheduled.drop 2 |>.take 1] (Protocol.initial [])).isNone = true := by decide +kernel

theorem undecoded_input_rejected :
    (ProtocolInterfaces.assemble timing program.env
      [scheduled.take 1, scheduled.drop 2 |>.take 1] (Protocol.initial [])).isNone = true :=
  by decide +kernel

/-- Three decoder jobs require 6000 ns of work on the single declared decoder. This quantifies
over every independently admitted retiming; the emitted 9450 ns schedule is not a premise. -/
theorem every_schedule_time_lower {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 1 body)
    (same : ProgramResourceBounds.SameInstructions scheduled candidate.ops) :
    6000 ≤ TextResourceAudit.completionNs timing program.env candidate.ops := by
  have ends := (TextResourceAudit.completion_le_iff timing program.env candidate.ops _).mp
    (Nat.le_refl (TextResourceAudit.completionNs timing program.env candidate.ops))
  have lower := ProgramResourceBounds.every_schedule_work_floor scheduled candidate same
    .decoders _ ends
  have work : ProgramResourceBounds.work timing program.env factories .decoders scheduled = 6000 :=
    by decide +kernel
  rw [work] at lower
  change 6000 ≤ 1 * TextResourceAudit.completionNs timing program.env candidate.ops at lower
  simpa only [Nat.one_mul] using lower

#verify_clean source
#verify_clean physical
#verify_clean protocol
#verify_clean inferred_chunks
#verify_clean actual_decoded_returns
#verify_clean resource_certificate
#verify_clean source_completion
#verify_clean all_returns_finish
#verify_clean concrete_completion
#verify_clean complete_file_certificate
#verify_clean missing_input_rejected
#verify_clean undecoded_input_rejected
#verify_clean every_schedule_time_lower
end FormalRV.Examples.MixedSystemCalls.AutomaticInterfaces
