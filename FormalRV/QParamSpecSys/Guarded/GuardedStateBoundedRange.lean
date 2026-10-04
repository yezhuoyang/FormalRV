import FormalRV.QParamSpecSys.Guarded.GuardedStateAssembly

/-! Bounded loop composition requires a body contract only for executed indices.
Public record and lease contracts need not authorize nonexistent iterations. -/
namespace FormalRV.QParamSpecSys.GuardedStateBoundedRange
open FormalRV.System.SysProg SystemInstrumentPaths GuardedStateAssembly
set_option autoImplicit false

theorem range_contract {timing : SysParams} {env : String → Nat} {bound : Nat}
    (allowed : Nat → Language) (invariant : Nat → Assertion)
    (peak : ∀ i memory protocol, invariant i memory protocol → memory.peak ≤ bound)
    (start count : Nat)
    (step : ∀ i, i ∈ List.range' start count → Contract timing env bound (allowed i)
      (invariant i) (invariant (i + 1))) :
    Contract timing env bound (trips allowed (List.range' start count))
      (invariant start) (invariant (start + count)) := by
  induction count generalizing start with
  | zero => exact empty_contract (peak start) (fun _ _ h ↦ h)
  | succ count ih =>
      rw [List.range'_succ]
      have first := step start (by simp)
      have rest := ih (start + 1) (fun i member ↦ step i (by
        rw [List.range'_succ]
        exact List.mem_cons_of_mem _ member))
      simpa only [Nat.add_assoc, Nat.add_comm 1] using sequence_contract first rest

#verify_clean range_contract
end FormalRV.QParamSpecSys.GuardedStateBoundedRange
