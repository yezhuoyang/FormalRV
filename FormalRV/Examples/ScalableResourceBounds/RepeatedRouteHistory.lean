import FormalRV.QParamSpecSys.Commands.DeclaredLowerBounds
import FormalRV.QParamSpecSys.Execution.ProtocolHistory
import FormalRV.QParamSpecSys.Execution.MixedProtocolExecution
import FormalRV.QParamSpecSys.Decode.ProtocolAssembly

/-! Three source-level gadget calls share their borrowed data only at disjoint times. Their
historical route tokens overlap, so unchanged route framing is insufficient. The actual text
has complete resource admission and a schedule-independent decoder-work lower bound. -/
namespace FormalRV.Examples.ScalableResourceBounds.RepeatedRouteHistory
open FormalRV.System.SysProg FormalRV.QParamSpecSys Protocol ProtocolFraming
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

sys_certify_service_bounded_resources from
  "FormalRV/Examples/ScalableResourceBounds/repeated_route_history.sysprog"

def firstOps := raw.take 4
def secondOps := (raw.drop 4).take 4
def thirdOps := raw.drop 8

def first : ProtocolAssembly.Execution timing program.env firstOps (Protocol.initial []) := by
  protocol_run_by_parts

def second : ProtocolAssembly.Execution timing program.env secondOps ⟨[], [], 2600⟩ := by
  protocol_run_by_parts

def third : ProtocolAssembly.Execution timing program.env thirdOps ⟨[], [], 5200⟩ := by
  protocol_run_by_parts

def afterSecond := framed (ProtocolHistory.retained program.env secondOps first.final) second.final
def afterThird := framed (ProtocolHistory.retained program.env thirdOps afterSecond) third.final

theorem second_reused : Protocol.run timing program.env secondOps first.final = some afterSecond :=
  ProtocolHistory.run_empty_entry second.run
    (by unfold ProtocolHistory.RecordsSeparate; decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem third_reused : Protocol.run timing program.env thirdOps afterSecond = some afterThird :=
  ProtocolHistory.run_empty_entry third.run
    (by unfold ProtocolHistory.RecordsSeparate; decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem partition : raw = firstOps ++ secondOps ++ thirdOps := by decide +kernel

theorem complete_reused_run : Protocol.run timing program.env raw (Protocol.initial []) =
    some afterThird := by
  rw [partition, Protocol.run_append, Protocol.run_append, first.run, Option.bind_some,
    second_reused, Option.bind_some, third_reused]

theorem all_records_preserved : afterThird.records.length = 3 ∧
    afterThird.routes.length = 1 ∧ Protocol.complete afterThird = true := by decide +kernel

def reusedProtocol : ProtocolAssembly.Execution timing program.env raw (Protocol.initial []) :=
  ⟨afterThird, complete_reused_run⟩

theorem reused_check : Protocol.check timing program.env [] (Materialize.asProgram raw) =
    some afterThird :=
  ProtocolAssembly.closed timing program.env raw reusedProtocol all_records_preserved.2.2

theorem selected_raw : IndexedSchedule.select execution.raw execution.schedule.order = raw := by
  decide +kernel

def executionReused : ScheduledResources.FileCertificate timing supply factories program :=
  {execution with
    region := {execution.region with
      protocol := by
        rw [selected_raw, reused_check]
        rfl}}

def vmReused : VMResources.ScheduledCertificate machineFields specFields program :=
  ⟨{certificate with execution := executionReused}, vm_certificate.source⟩

theorem unchanged_route_frame_inapplicable :
    ¬ Separate program.env first.final (secondOps[0]'(by decide +kernel)) := by decide +kernel

def emptyCursor : MixedProtocolExecution.Cursor timing program.env :=
  ⟨⟨[], [], 2600⟩, secondOps, second.final, second.run⟩

def routesReused := emptyCursor.withExtraRoutes first.final.routes

theorem route_cursor_exact : routesReused.target.routes = second.final.routes := by decide +kernel

def cursors : List (MixedProtocolExecution.Cursor timing program.env) :=
  [⟨Protocol.initial [], firstOps, first.final, first.run⟩,
   ⟨⟨[], [], 2600⟩, secondOps, second.final, second.run⟩,
   ⟨⟨[], [], 5200⟩, thirdOps, third.final, third.run⟩]

def automatic := (MixedProtocolExecution.weave timing program.env raw cursors 0).get
  (by decide +kernel)

theorem automatic_protocol : ∃ result, Protocol.run timing program.env raw (Protocol.initial []) =
    some result ∧ Protocol.complete result = true := by
  obtain ⟨result, ran, records, _, _⟩ := automatic.plan.execute
    (global := Protocol.initial []) (by decide +kernel) (by decide +kernel) rfl
  have completed : Protocol.complete (MixedProtocolExecution.aggregate automatic.final) = true :=
    by decide +kernel
  exact ⟨result, ran, (MixedProtocolExecution.complete_of_records_perm records).trans completed⟩

def delayedGate : SysOp :=
  {firstOps[1]'(by decide +kernel) with startAt := ⟨.lit 3300, .ns⟩}

def oldRouteUser := (MixedProtocolExecution.certifyLocal timing program.env [delayedGate]
  ⟨[], first.final.routes, 0⟩).get (by decide +kernel)

def replacingRoute := (MixedProtocolExecution.certifyLocal timing program.env
  [secondOps[0]'(by decide +kernel)] (Protocol.initial [])).get (by decide +kernel)

theorem invalidated_future_route_refused :
    (MixedProtocolExecution.weave timing program.env
      [secondOps[0]'(by decide +kernel), delayedGate] [oldRouteUser, replacingRoute] 0).isSome = false :=
  by decide +kernel

theorem earlier_clock_accepted : Protocol.run timing program.env secondOps
    {first.final with lastStart := 0} = some afterSecond :=
  ProtocolHistory.run_earlier_clock 0 second_reused (by decide +kernel) (Nat.zero_le _)

theorem later_clock_refused : Protocol.run timing program.env secondOps
    {first.final with lastStart := 2601} = none := by decide +kernel

def pendingForeign : Protocol.State := ⟨[⟨(.syndrome, 99), 0, none⟩], [], 0⟩

theorem pending_history_not_hidden : Protocol.complete
    (framed (ProtocolHistory.retained program.env secondOps pendingForeign) second.final) = false :=
  by decide +kernel

theorem observations : TextResourceAudit.ScheduledMatches certificate 2 7800 := by decide +kernel

theorem every_schedule {body : SysProg}
    (candidate : VerifiedResources.Certificate timing program.env supply factories 2 body)
    (same : ProgramResourceBounds.SameInstructions raw candidate.ops) :
    2 ≤ candidate.ledger.peak ∧
      3300 ≤ TextResourceAudit.completionNs timing program.env candidate.ops :=
  lower_certificate.every_schedule candidate same

#verify_clean first
#verify_clean second
#verify_clean third
#verify_clean second_reused
#verify_clean third_reused
#verify_clean complete_reused_run
#verify_clean all_records_preserved
#verify_clean reused_check
#verify_clean executionReused
#verify_clean vmReused
#verify_clean unchanged_route_frame_inapplicable
#verify_clean routesReused
#verify_clean route_cursor_exact
#verify_clean automatic
#verify_clean automatic_protocol
#verify_clean invalidated_future_route_refused
#verify_clean earlier_clock_accepted
#verify_clean later_clock_refused
#verify_clean pending_history_not_hidden
#verify_clean observations
#verify_clean every_schedule
end FormalRV.Examples.ScalableResourceBounds.RepeatedRouteHistory
