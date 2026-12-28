import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily
import FormalRV.QParamSpecSys.CallMemory.CallEventOrder

/-!
# One saved opaque call over a physical data register

This module certifies one saved opaque call over an arbitrary physical data register (`inData`,
`dataScope`, `certificate`, `peak`). The closed-call roundtrip theorem replaces replay of the
caller's full live-qubit ledger: only the call's own borrowed and private footprint is checked, and
unrelated data qubits stay symbolic.
-/
namespace FormalRV.QParamSpecSys.ClosedCallMemoryOne
open FormalRV.System.SysProg CallMemory CallMemoryClosedFamily
set_option autoImplicit false

theorem mem_data (width : Nat) (key : Lifetimes.Key) :
    key ∈ VerifiedResources.dataInputs width ↔ key.1 = .data ∧ key.2 < width := by
  rcases key with ⟨reg, index⟩
  simp [VerifiedResources.dataInputs, List.mem_map, Prod.mk.injEq, and_comm, eq_comm]

def inData (width : Nat) (key : Lifetimes.Key) : Bool :=
  key.1 == .data && decide (key.2 < width)

theorem dataScope (width : Nat) (summary : Summary) (valid : summary.valid = true)
    (borrowed : summary.borrowed.all (inData width) = true)
    (priv : summary.privateKeys.all (fun key ↦ !inData width key) = true)
    (outputs : summary.outputs = []) : Scope (VerifiedResources.dataInputs width) summary where
  valid := valid
  borrowed := by
    intro key member
    apply (mem_data width key).mpr
    simpa only [inData, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using
      List.all_eq_true.mp borrowed key member
  privateApart := by
    intro key member inside
    have rejected := List.all_eq_true.mp priv key member
    have included := (mem_data width key).mp inside
    simp [inData, included.1, included.2] at rejected
  outputs := outputs

def certificate (timing : SysParams) (env : String → Nat) (width : Nat) (summary : Summary)
    (valid : summary.valid = true) (borrowed : summary.borrowed.all (inData width) = true)
    (priv : summary.privateKeys.all (fun key ↦ !inData width key) = true)
    (outputs : summary.outputs = []) :
    Certificate timing env [.call summary] (VerifiedResources.dataInputs width) where
  final := returned (initial (VerifiedResources.dataInputs width)) summary
  executed := by
    let scope := dataScope width summary valid borrowed priv outputs
    have order := interval scope
    rw [CallEventOrder.canonical]
    · exact roundtrip timing env 0
        (initial_closed _ _ (Nat.le_refl _)) scope (Nat.zero_le _)
    · simp [CallEventOrder.check, CallEventOrder.after, unsorted,
        CallMemoryIterations.before, Event.time, Event.rank]
      refine decide_eq_true ?_
      by_cases positive : summary.start < summary.finish
      · exact Or.inl positive
      · exact Or.inr ⟨by omega, by simp [positive]⟩
  uniqueInputs := VerifiedResources.dataInputs_unique width
  closed := rfl

theorem peak (timing : SysParams) (env : String → Nat) (width : Nat) (summary : Summary)
    (valid : summary.valid = true) (borrowed : summary.borrowed.all (inData width) = true)
    (priv : summary.privateKeys.all (fun key ↦ !inData width key) = true)
    (outputs : summary.outputs = []) :
    (certificate timing env width summary valid borrowed priv outputs).final.peak =
      width + summary.privateSlots := by
  simp [certificate, returned, initial, Lifetimes.initial, VerifiedResources.dataInputs]

#verify_clean mem_data
#verify_clean dataScope
#verify_clean certificate
#verify_clean peak
end FormalRV.QParamSpecSys.ClosedCallMemoryOne
