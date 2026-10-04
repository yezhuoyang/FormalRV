import FormalRV.QParamSpecSys.SourceChecks.SourceOwnership

/-! The faster decision procedure preserves the existing ownership predicate.
Only regions containing no calls take the primitive shortcut. Physical admission
must still check primitive qubit use, lifetimes, protocol and machine capacity. -/
namespace FormalRV.Examples.ScalableResourceBounds.OwnershipDecision
open FormalRV.QParamSpecSys.SourceOwnership

def primitive : Region := ⟨0, 100, [(.data, 0)], false⟩
def callA : Region := ⟨0, 100, [(.data, 0)], true⟩
def disjointCall : Region := ⟨0, 100, [(.data, 1)], true⟩
def followingCall : Region := ⟨100, 200, [(.data, 0)], true⟩

theorem primitive_scope : Safe [primitive, primitive] := by decide +kernel
theorem disjoint_calls : Safe [callA, disjointCall] := by decide +kernel
theorem consecutive_calls : Safe [callA, followingCall] := by decide +kernel
theorem shared_calls_rejected : ¬ Safe [callA, callA] := by decide +kernel
theorem shared_primitive_rejected : ¬ Safe [callA, primitive] := by decide +kernel

#verify_clean primitive_scope
#verify_clean disjoint_calls
#verify_clean consecutive_calls
#verify_clean shared_calls_rejected
#verify_clean shared_primitive_rejected
end FormalRV.Examples.ScalableResourceBounds.OwnershipDecision
