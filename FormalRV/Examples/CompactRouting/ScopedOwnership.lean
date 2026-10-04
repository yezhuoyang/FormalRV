import FormalRV.Examples.CompactRouting.ScopedSourceAdmission
import FormalRV.QParamSpecSys.SourceAssembly.SourceOwnershipClock
import FormalRV.QParamSpecSys.Commands.VMResources

/-! Whole-call ownership of every compact routing iteration, composed with the saved source
service and completion proofs. Each helper retains both borrowed qubits for its entire span.
-/
namespace FormalRV.Examples.CompactRouting.ScopedOwnership
open QParamSpecSys FormalRV.System.SysProg Materialize AllCounts SourceLink
open FormalRV.QParamSys.Parser SourceOwnership
open ScopedSourceAdmission (file)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000

def localBlock (limited : Bool) (n i : Nat) :
    Block timing (output limited).gadgets [("n", n)] [("i", i)] [] 0 (body limited) := by
  cases limited <;> ownership_by_parts

def localRegions (limited : Bool) : List Region :=
  [⟨0, 1000, [⟨.data, 0⟩, ⟨.data, 1⟩], false⟩,
   ⟨if limited then 1000 else 0, if limited then 2000 else 1000,
     [⟨.data, 2⟩, ⟨.data, 3⟩], true⟩,
   ⟨1000, 1200, [⟨.data, 0⟩, ⟨.data, 1⟩], false⟩]

theorem local_regions (limited : Bool) (n i : Nat) :
    (localBlock limited n i).regions = localRegions limited := by
  cases limited <;> rfl

theorem local_bounds (limited : Bool) (n i : Nat) :
    OwnershipIntervals.Bounds (localBlock limited n i).regions 0 (period limited) := by
  rw [local_regions]
  cases limited <;> simp [OwnershipIntervals.Bounds, localRegions, period]

def regions (limited : Bool) (n i : Nat) : List Region :=
  (localBlock limited n i).regions.map (SourceOwnershipClock.region (i * period limited))

theorem iteration_safe (limited : Bool) (n i : Nat) : Safe (regions limited n i) :=
  SourceOwnershipClock.safe _ (localBlock limited n i).safe

theorem iteration_bounds (limited : Bool) (n i : Nat) :
    OwnershipIntervals.Bounds (regions limited n i) (i * period limited)
      ((i + 1) * period limited) := by
  simpa only [Nat.zero_add, Nat.add_mul, Nat.one_mul, Nat.add_comm] using
    SourceOwnershipClock.bounds (i * period limited) (local_bounds limited n i)

def ownership (limited : Bool) (n : Nat) : SourceOwnership.Certificate timing (file limited n) := by
  refine ⟨(List.range n).flatMap (regions limited n), ?_, ?_⟩
  · change Exposes timing (output limited).gadgets [("n", n)] [] [] 0 (output limited).body _
    rw [source_shape]
    apply OwnershipLoopAssembly.exposed (regions limited n) (first := 0) (step := period limited)
    · rfl
    · rfl
    · cases limited <;> rfl
    · intro i inside
      simpa only [Nat.zero_add] using
        SourceOwnershipClock.exposes (localBlock limited n i).source (i * period limited)
  · apply OwnershipLoopAssembly.ordered (regions limited n) (fun i ↦ i * period limited)
      (fun i ↦ (i + 1) * period limited) n
    · intro i _; exact iteration_safe limited n i
    · intro i _; exact iteration_bounds limited n i
    · intro i j before _
      exact Nat.mul_le_mul_right (period limited) (Nat.succ_le_of_lt before)

theorem source_obligations (limited : Bool) (n : Nat) :
    Nonempty (VMResources.SourceObligations timing (supply limited) [] (fields limited n)
      (file limited n) (n * period limited)) := by
  obtain ⟨services⟩ := ScopedSourceAdmission.source_services limited n
  exact ⟨⟨ownership limited n, services, ⟨9, ScopedSourceAdmission.source_completion limited n⟩⟩⟩

#verify_clean localBlock
#verify_clean local_regions
#verify_clean local_bounds
#verify_clean iteration_safe
#verify_clean iteration_bounds
#verify_clean ownership
#verify_clean source_obligations

end FormalRV.Examples.CompactRouting.ScopedOwnership
