import FormalRV.Examples.CompactGuardedFrames.CellResources
import FormalRV.QParamSpecSys.Guarded.GuardedScheduledResources

/-! Compose the saved cell service contract through the two-call batch and the symbolic loop.
All six canonical service axes are checked. Parallel calls add their complete reservations;
serial calls reuse capacity only after return. No whole-program branch list is constructed.
-/
namespace FormalRV.Examples.CompactGuardedFrames.Services
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemInstrumentPaths SystemInstrumentTrace GadgetServices GuardedServiceAssembly
open CellResources
open SourceSSA (Variant period delay)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def batch (variant : Variant) (n i : Nat) : Language :=
  append (language n 0 (2 * i) (i * period variant))
    (language n 1 (2 * i + 1) (i * period variant + delay variant))
def program (variant : Variant) (n : Nat) : Language :=
  trips (batch variant n) (List.range n)
def profile (variant : Variant) : Profile :=
  if variant = .fast then ⟨2, 0, 2, 8, 0, 2⟩ else CellResources.profile
def window (variant : Variant) (start count : Nat) : Reservation :=
  ⟨start * period variant, (start + count) * period variant, profile variant⟩

theorem source_paths (variant : Variant) (n : Nat) :
    SystemExecutionPaths.language (SourceSSA.output variant).gadgets (SourceSSA.globals n) 1
      (SourceSSA.scope n) 0 (SourceSSA.output variant).body = program variant n := by
  rw [SourceSSA.source_shape, SourceSSA.gadgets_same]
  change trips (fun i ↦ append
    (language n 0 (2 * (0 + i)) (0 + i * period variant + 0))
    (language n 1 ((0 + i) * 2 + 1) (0 + i * period variant + delay variant)))
      (List.range n) = _
  apply congrArg (fun languages : Nat → Language ↦ trips languages (List.range n))
  funext i
  simp only [batch, Nat.zero_add, Nat.add_zero, Nat.mul_comm]

theorem cell_service (n q slot time : Nat) :
    GuardedServiceContracts.Contract timing env [] (CellResources.window time)
      (language n q slot time) (fun _ ↦ True) := by
  intro trace permitted
  obtain ⟨chosen, rfl⟩ := paths_exact n q slot time trace permitted
  exact ⟨service n q slot time chosen, trivial⟩

theorem batch_service (variant : Variant) (n i : Nat) :
    GuardedServiceContracts.Contract timing env [] (window variant i 1)
      (batch variant n i) (fun _ ↦ True) := by
  rintro trace ⟨first, second, leftPath, rightPath, rfl⟩
  obtain ⟨left, _⟩ := cell_service n 0 (2 * i) (i * period variant) first leftPath
  obtain ⟨right, _⟩ := cell_service n 1 (2 * i + 1)
    (i * period variant + delay variant) second rightPath
  by_cases fast : variant = .fast
  · subst variant
    refine ⟨GuardedScheduledResources.parallelServices left right (window .fast i 1)
      ?_ ?_ ?_ ?_, trivial⟩
    · simp [window, period, Nat.add_mul]
    · simp [window, CellResources.window, period, Nat.add_mul]
    · simp [window, CellResources.window, period, delay, Nat.add_mul]
    · intro axis
      cases axis <;>
        simp [CellResources.window, window, profile, CellResources.profile, Profile.capacity]
  · refine ⟨GuardedServiceAssembly.sequential left right (window variant i 1)
      ?_ ?_ ?_ ?_ ?_ ?_, trivial⟩
    · simp [window, period, fast, Nat.add_mul]
    · simp [window, CellResources.window, period, fast, Nat.add_mul]
    · simp [window, CellResources.window, period, delay, fast, Nat.add_mul]
    · simp [CellResources.window, delay, fast]
    · intro axis
      simp [window, profile, fast, CellResources.window]
    · intro axis
      simp [window, profile, fast, CellResources.window]

theorem program_service (variant : Variant) (n : Nat) :
    GuardedServiceContracts.Contract timing env [] (window variant 0 n)
      (program variant n) (fun _ ↦ True) := by
  have composed := GuardedServiceContracts.range_contract (fun i ↦ i * period variant)
    (fun _ _ h ↦ Nat.mul_le_mul_right _ h) (profile variant) (batch variant n)
    (fun _ _ _ ↦ True) (fun _ ↦ trivial) (fun i ↦ batch_service variant n i)
    (fun _ _ _ _ _ _ ↦ trivial) 0 n
  simpa only [program, window, GuardedServiceContracts.window, List.range_eq_range',
    Nat.zero_add, Nat.zero_mul] using composed

theorem machine_profile (variant : Variant) (axis : MachineContract.Axis) :
    (profile variant).capacity axis ≤ MachineContract.capacity (Specifications.supply variant)
      axis := by
  cases variant <;> cases axis <;> decide +kernel

theorem source_service (variant : Variant) (n : Nat) (trace : List Event)
    (permitted : SystemExecutionPaths.language (SourceSSA.output variant).gadgets
      (SourceSSA.globals n) 1 (SourceSSA.scope n) 0 (SourceSSA.output variant).body trace) :
    ∃ checked : Implementation timing env [] (window variant 0 n) trace,
      (∀ axis time, Laws.loadAt
        (MachineContract.weight timing env axis (extra := VerifiedResources.factoryDemand []))
        (MachineContract.traceWindows timing env checked.ops) time ≤
          MachineContract.capacity (Specifications.supply variant) axis) ∧
      TextResourceAudit.completionNs timing env checked.ops ≤ period variant * n := by
  rw [source_paths] at permitted
  obtain ⟨checked, _⟩ := program_service variant n trace permitted
  refine ⟨checked, ?_, ?_⟩
  · intro axis time
    have bounded := GadgetServices.check_load_bound checked.services axis time
    apply bounded.trans
    unfold Reservation.load
    split
    · exact machine_profile variant axis
    · exact Nat.zero_le _
  · simpa [window, Nat.mul_comm] using completion_bound checked

#verify_clean source_paths
#verify_clean cell_service
#verify_clean batch_service
#verify_clean program_service
#verify_clean machine_profile
#verify_clean source_service
end FormalRV.Examples.CompactGuardedFrames.Services
