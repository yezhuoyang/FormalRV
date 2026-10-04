import FormalRV.QParamSpecSys.SourceAssembly.ClockLifetimeContract
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary
import FormalRV.QParamSpecSys.CallMemory.ClosedCallerAssembly
import FormalRV.QParamSpecSys.Normalization.OperandNormalization
import FormalRV.QParamSpecSys.CallMemory.ClockFrames

/-! Preserve canonical summary identities and closed-call scopes under operand normalization,
injective relocation and clock translation. The full borrowed/private sets are retained. -/
namespace FormalRV.QParamSpecSys.CallSummaryCoordinates
open FormalRV.System.SysProg CallMemory CallMemoryClosedFamily
set_option autoImplicit false

theorem normalized_inputs (env : String → Nat) (ops : List SysOp) :
    SourceServices.localInputs env (ops.map (OperandNormalization.operation env)) =
      SourceServices.localInputs env ops := by
  simpa only [OperandNormalization.qubit_fn, List.map_id] using
    (IdentityTransport.local_inputs OperandNormalization.identity env env
      (OperandNormalization.images env ops)).symm

theorem normalized_private (env : String → Nat) (ops : List SysOp) :
    ((ops.map (OperandNormalization.operation env)).flatMap (LifetimeFrame.opened env)).eraseDups =
      (ops.flatMap (LifetimeFrame.opened env)).eraseDups := by
  simpa only [OperandNormalization.qubit_fn, List.map_id] using
    (IdentityTransport.private_keys OperandNormalization.identity env env
      (OperandNormalization.images env ops)).symm

theorem clock_private (env : String → Nat) (delta : Nat) (ops : List SysOp) :
    ((ops.map (ClockTranslation.operation env delta)).flatMap (LifetimeFrame.opened env)).eraseDups =
      (ops.flatMap (LifetimeFrame.opened env)).eraseDups := by
  simp only [List.flatMap_map, LifetimeFrame.opened,
    ClockTranslation.allocation, ClockTranslation.workspace]
  rfl

theorem scope_image (rho : IdentityTransport.Renaming) {inputs : List Lifetimes.Key}
    {summary : Summary} (scope : Scope inputs summary) :
    Scope (inputs.map rho.qubit) (IdentityTransport.frameSummary rho summary) := by
  refine ⟨by rw [IdentityTransport.summary_valid]; exact scope.valid, ?_, ?_, ?_⟩
  · intro key member
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨old, scope.borrowed present, rfl⟩
  · intro key member inside
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨other, retained, same⟩ := List.mem_map.mp inside
    have equal := rho.qubit_injective same
    exact scope.privateApart old present (equal ▸ retained)
  · simp only [IdentityTransport.frameSummary, scope.outputs, List.map_nil]

theorem scope_clock (delta : Nat) {inputs : List Lifetimes.Key} {summary : Summary}
    (scope : Scope inputs summary) : Scope inputs (ClockTranslation.frameSummary delta summary) := by
  refine ⟨by rw [ClockTranslation.summary_valid]; exact scope.valid,
    scope.borrowed, scope.privateApart, ?_⟩
  simp only [ClockTranslation.frameSummary, scope.outputs, List.map_nil]

#verify_clean normalized_inputs
#verify_clean normalized_private
#verify_clean clock_private
#verify_clean scope_image
#verify_clean scope_clock
end FormalRV.QParamSpecSys.CallSummaryCoordinates
