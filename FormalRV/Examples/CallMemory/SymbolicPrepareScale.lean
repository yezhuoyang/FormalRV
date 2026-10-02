import FormalRV.Examples.CallMemory.SymbolicPrepare
import Mathlib.Util.CountHeartbeats

/-! Both sizes specialize the same symbolic file theorem. Heartbeat counts expose any accidental
unrolling during specialization; these commands do not replace kernel proof checking.
-/
namespace FormalRV.Examples.CallMemory.SymbolicPrepareScale
open FormalRV.QParamSpecSys SymbolicPrepare

theorem fresh_ancilla_frames (env : String → Nat) (i j : Nat) (distinct : i ≠ j) :
    List.Disjoint ((body i).flatMap (fun op ↦ Lifetimes.keysOf env 1 op.qubits))
      ((body j).flatMap (fun op ↦ Lifetimes.keysOf env 1 op.qubits)) := by
  simpa [body, operation, Lifetimes.keysOf, Lifetimes.siteKeys,
    siteKeysAt, nexpr_eval] using distinct.symm

#count_heartbeats in
theorem one_call :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point 1)) :=
  file_certificate 1 (by decide +kernel)

#count_heartbeats in
theorem hundred_thousand_calls :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point 100000)) :=
  file_certificate 100000 (Nat.le_refl _)

#verify_clean one_call
#verify_clean hundred_thousand_calls
#verify_clean fresh_ancilla_frames
end FormalRV.Examples.CallMemory.SymbolicPrepareScale
