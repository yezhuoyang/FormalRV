import FormalRV.QParamSpecSys.CallLeases.CallMemoryPortTransport

/-! Seal a saved opaque-memory execution at any permutation of the same input ports. This is
certificate transport, not another interpreter run. Complete lease readiness, both historical
peaks and every frame are preserved, so a parent cannot discard its child's reservations. -/
namespace FormalRV.QParamSpecSys.CallMemoryPermutedInputs
open FormalRV.System.SysProg Lifetimes CallMemoryPortTransport
set_option autoImplicit false

theorem initial {actual reference : List Key} (order : actual.Perm reference) :
    Equivalent (CallMemory.initial actual) (CallMemory.initial reference) :=
  ⟨⟨order.map (fun key ↦ (⟨key, 0⟩ : Lease)), order.length_eq, rfl⟩, rfl, order.length_eq⟩

variable {timing : SysParams} {env : String → Nat} {actions : List CallMemory.Action}
  {inputs reference : List Key}

noncomputable def transport (saved : CallMemory.Certificate timing env actions reference)
    (order : inputs.Perm reference) : CallMemory.Certificate timing env actions inputs where
  final := (CallMemoryPortTransport.run (initial order) saved.executed).choose
  executed := (CallMemoryPortTransport.run (initial order) saved.executed).choose_spec.1
  uniqueInputs := decide_eq_true (order.nodup_iff.mpr (of_decide_eq_true saved.uniqueInputs))
  closed := (CallMemoryPortTransport.run (initial order) saved.executed).choose_spec.2.frames.trans
    saved.closed

theorem equivalent (saved : CallMemory.Certificate timing env actions reference)
    (order : inputs.Perm reference) : Equivalent (transport saved order).final saved.final :=
  (CallMemoryPortTransport.run (initial order) saved.executed).choose_spec.2

theorem peak (saved : CallMemory.Certificate timing env actions reference)
    (order : inputs.Perm reference) : (transport saved order).final.peak = saved.final.peak :=
  (equivalent saved order).peak

theorem returned (saved : CallMemory.Certificate timing env actions reference)
    (order : inputs.Perm reference) :
    ((transport saved order).final.outside.live.map Lease.key).Perm
      (saved.final.outside.live.map Lease.key) := (equivalent saved order).outside.live.map Lease.key

#verify_clean initial
#verify_clean transport
#verify_clean equivalent
#verify_clean peak
#verify_clean returned
end FormalRV.QParamSpecSys.CallMemoryPermutedInputs
