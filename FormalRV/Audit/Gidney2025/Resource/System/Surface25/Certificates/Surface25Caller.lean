import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Certificates.Surface25Summary
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Admission.Surface25DecoderGroup
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25CallerData
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25CallerTables

/-! Whole-source opaque memory and service admission for the distance-25 engineering component.
The caller has one saved extraction contract and the explicit trailing decoder. Its separate
physical protocol/SSA certificate and schedule-independent lower bound are not supplied here. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25Caller
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25LocalSource
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

def tailBlock : SourceServices.Block timing program.gadgets program.witness fields
    Surface25LocalServices.extra [] [] 0 (.op decoder) :=
  Surface25DecoderGroup.block
#verify_clean tailBlock

def joined : SourceServices.Block timing program.gadgets program.witness fields
    Surface25LocalServices.extra [] [] 0 (.seq (.call "surfaceRound" args callTime) (.op decoder)) :=
  ⟨Surface25Summary.call.groups ++ tailBlock.groups,
    Surface25Summary.call.actions ++ tailBlock.actions,
    .seq Surface25Summary.call.layout tailBlock.layout,
    Surface25Summary.call.registry.append tailBlock.registry⟩
#verify_clean joined

def caller : SourceServices.Block timing program.gadgets program.witness fields
    Surface25LocalServices.extra [] [] 0 program.body := joined
#verify_clean caller

theorem exact_ops : caller.groups.flatMap GadgetServices.CertifiedGroup.ops = Surface25Trace.ops :=
  caller.layout.expands.unique Surface25Trace.source
#verify_clean exact_ops

theorem summary_exact : Surface25Summary.summary = Surface25CallerData.summary :=
  congrArg (fun borrowed ↦ (⟨0, 202175, borrowed, Surface25PrivateKeys.keys, 508, []⟩ :
    CallMemory.Summary)) Surface25CallerData.borrowed_exact.symm

theorem actions_exact : caller.actions = Surface25CallerData.actions := by
  change [CallMemory.Action.call Surface25Summary.summary,
    .primitive (Materialize.instantiateOp program.witness 0 decoder)] = _
  rw [summary_exact]
  rfl

theorem reservations_exact : caller.groups.map GadgetServices.CertifiedGroup.reservation =
    Surface25CallerTables.reservations := by rfl

theorem services : ReservationAdmission.fits caller.groups
    (MachineContract.capacity Surface25ServiceBounds.supply) = true := by
  rw [← ServiceSweepAdmission.caller_eq]
  unfold ServiceSweepAdmission.caller
  rw [reservations_exact]
  exact Surface25CallerTables.services

def memory := CallSummaryAssembly.withMemoryActions Surface25CallerData.memory
  caller.actions actions_exact.symm

theorem memory_final : memory.final = Surface25CallerData.memory.final :=
  CallSummaryAssembly.withMemoryActions_final Surface25CallerData.memory caller.actions
    actions_exact.symm

def admission : SourceServices.Certificate timing Surface25LocalServices.extra fields
    Surface25ServiceBounds.supply program where
  block := caller
  declarations := Surface25CallerTables.declarations
  source := caller.layout.expands
  accepted := services
  totals := Surface25CallerTables.totals
  totalsBound := Surface25CallerTables.totals_bound
  totalsClosed := Surface25CallerTables.totals_closed
  budget := budget
  budgetBound := budget_declared
  memory := memory
  memoryCapacity := ((congrArg CallMemory.State.peak memory_final).trans
    Surface25CallerData.peak).le.trans Surface25CallerTables.capacity
  memoryBudget := ((congrArg CallMemory.State.peak memory_final).trans
    Surface25CallerData.peak).le.trans Surface25CallerTables.budget_room

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load caller.groups axis time ≤
      MachineContract.capacity Surface25ServiceBounds.supply axis :=
  admission.services_fit axis time

theorem exact_peak : admission.memory.final.peak = 1133 :=
  (congrArg CallMemory.State.peak memory_final).trans Surface25CallerData.peak

theorem no_private_returns : admission.memory.final.outside.live.map Lifetimes.Lease.key =
    Surface25Memory.inputs :=
  (congrArg (fun state : CallMemory.State ↦ state.outside.live.map Lifetimes.Lease.key)
    memory_final).trans Surface25CallerData.returned

theorem borrowed_lock : admission.memory.final.outside.live.all
    (fun lease ↦ decide (lease.busyUntil = 202175)) = true :=
  (congrArg (fun state : CallMemory.State ↦ state.outside.live.all
    (fun lease ↦ decide (lease.busyUntil = 202175))) memory_final).trans Surface25CallerData.locked

#verify_clean admission
#verify_clean summary_exact
#verify_clean actions_exact
#verify_clean reservations_exact
#verify_clean services
#verify_clean memory_final
#verify_clean all_services
#verify_clean exact_peak
#verify_clean no_private_returns
#verify_clean borrowed_lock
end FormalRV.Audit.SystemPaperInputs.Surface25Caller
