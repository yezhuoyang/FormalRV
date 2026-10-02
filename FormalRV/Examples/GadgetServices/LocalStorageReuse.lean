import FormalRV.Examples.GadgetServices.ParametricCalls

/-! Automatic reuse follows the typed source registry. A primitive finishes at 100 ns,
while its opaque call keeps the borrowed qubit busy until the declared 1000 ns return. -/
namespace FormalRV.Examples.GadgetServices.LocalStorageReuse
open FormalRV.System.SysProg FormalRV.QParamSpecSys ParametricCalls
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def automatic (i : Nat) := ((child i).registry.localProof (storage i)).get (by rfl)

theorem every_peak (i : Nat) : (automatic i).memory.final.peak = 1 := by rfl
theorem every_ledger (i : Nat) : (automatic i).memory.final.outside = output i := by rfl

theorem original_checker (i : Nat) :
    (child i).registry.localProof (storage i) =
      CallContractAssembly.LocalProof.certify (storage i) (child i).actions :=
  (child i).registry.localProof_eq (storage i)

theorem opaque_boundary (i : Nat) : (local_block i).registry.isPrimitive = false := by rfl

def opaqueCallProof := ((local_block 0).registry.localProof (storage 0)).get (by decide +kernel)

theorem distinct_return_times :
    ((automatic 0).memory.final.outside.live.map Lifetimes.Lease.busyUntil) = [100] ∧
      (opaqueCallProof.memory.final.outside.live.map Lifetimes.Lease.busyUntil) = [1000] := by
  decide +kernel

#verify_clean automatic
#verify_clean every_peak
#verify_clean every_ledger
#verify_clean original_checker
#verify_clean opaque_boundary
#verify_clean opaqueCallProof
#verify_clean distinct_return_times
end FormalRV.Examples.GadgetServices.LocalStorageReuse
