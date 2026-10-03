import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedCallerMemory
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.RepeatedCalls.Surface25RepeatedReservations
import FormalRV.Audit.Gidney2025.Resource.System.Surface25.Ownership.Surface25CallerTables
import FormalRV.QParamSpecSys.SourceAdmissionAssembly

/-! Source service admission for the actual 109389-operation file. The caller composes
saved gadget summaries and explicit decoders, retaining exact private release and all
service capacities without replaying the extraction inside the memory proof. -/
namespace FormalRV.Audit.SystemPaperInputs.Surface25RepeatedAdmission
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open Surface25Completion Surface25ServiceBounds
open Surface25RepeatedSource (file)
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 64000000

theorem actions_exact : Surface25RepeatedBlocks.parsed.actions =
    CallMemoryIterations.actions Surface25RepeatedSummary.actions 21 :=
  Surface25RepeatedSummary.caller_actions 21

noncomputable def memory := SourceAdmissionAssembly.copyMemoryActions
  (Surface25RepeatedCallerMemory.memory 21) Surface25RepeatedBlocks.parsed.actions actions_exact.symm

theorem memory_final : memory.final = (Surface25RepeatedCallerMemory.memory 21).final :=
  SourceAdmissionAssembly.copyMemoryActions_final (Surface25RepeatedCallerMemory.memory 21)
    Surface25RepeatedBlocks.parsed.actions actions_exact.symm

theorem declarations : Materialize.declarationsOK file.witness file.gadgets = true := by
  rw [Surface25RepeatedSource.same_globals, Surface25RepeatedSource.same_gadgets]
  exact Surface25CallerTables.declarations

theorem peak : memory.final.peak = 1133 :=
  (congrArg CallMemory.State.peak memory_final).trans
    (Surface25RepeatedCallerMemory.exact_peak 20)

noncomputable def admission : SourceServices.Certificate timing
    (VerifiedResources.factoryDemand factories) Surface25ParsedSpec.fields supply file :=
  SourceAdmissionAssembly.ofPeak timing (VerifiedResources.factoryDemand factories)
    Surface25ParsedSpec.fields supply file Surface25RepeatedBlocks.parsed declarations
    Surface25RepeatedReservations.parsed_admitted (Surface25ParsedFile.totals 21) rfl rfl
    Surface25ParsedSpec.upper Surface25ParsedSpec.upper_declared memory 1133 peak
    Surface25CallerTables.capacity (by change 1133 ≤ 1352; omega)

theorem exact_peak : admission.memory.final.peak = 1133 := peak

theorem no_private_returns : admission.memory.final.outside.live.map Lifetimes.Lease.key =
    Surface25Memory.inputs :=
  (congrArg (fun state : CallMemory.State ↦ state.outside.live.map Lifetimes.Lease.key)
    memory_final).trans (Surface25RepeatedCallerMemory.returned_keys 21)

theorem all_services (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load admission.block.groups axis time ≤ MachineContract.capacity supply axis :=
  admission.services_fit axis time

#verify_clean actions_exact
#verify_clean memory
#verify_clean memory_final
#verify_clean declarations
#verify_clean peak
#verify_clean admission
#verify_clean exact_peak
#verify_clean no_private_returns
#verify_clean all_services
end FormalRV.Audit.SystemPaperInputs.Surface25RepeatedAdmission
