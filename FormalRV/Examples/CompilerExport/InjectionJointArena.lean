import FormalRV.Compile.System.Physical.SystemArenaPrimitive
import FormalRV.Examples.CompilerExport.InjectionJointCertificate

/-!
One common physical-key arena for all 42 actual joint-check circuits. Independent reads of the
original physical keys agree with relocating the existing local primitives, position for
position. Every private check wire has its own coordinate, including checks that overlap.

The 57 named coordinates are a static semantic space, not a simultaneous allocation claim.
The existing chronological resource ledger separately proves live ownership and its peak.
These address facts do not yet equate interleaved reset/readout execution with the serial run.
-/

namespace FormalRV.Examples.CompilerExport.InjectionJointArena

open FormalRV.Compile FormalRV.Compile.SystemSurgery

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev layout := InjectionJointReadback.keyLayout
abbrev checks := InjectionJointCertificate.checks

def atoms (check : Check) : List SystemCheckPhase.Resolved :=
  (check.atoms.mapM (SystemArenaPrimitive.resolveAtom layout)).getD []

macro "joint_arena_decide" : tactic => `(tactic|
  (simp only [atoms, checks]
   joint_certificate_decide))

theorem arena_dimensions : layout.targets.length = 14 ∧ layout.checks.length = 42 ∧
    (SystemPhysicalArena.keys layout).length = 57 := by decide +kernel

theorem exact_block_and_carrier_coordinates :
    SystemPhysicalArena.resolve layout (.data, 0) = some 0 ∧
      SystemPhysicalArena.resolve layout (.data, 6) = some 6 ∧
      SystemPhysicalArena.resolve layout (.anc, 0) = some 7 ∧
      SystemPhysicalArena.resolve layout (.anc, 6) = some 13 ∧
      SystemPhysicalArena.resolve layout (.anc, 21) = some 14 := by decide +kernel

theorem exact_private_check_coordinates :
    SystemPhysicalArena.resolve layout (.anc, 22) = some 15 ∧
      SystemPhysicalArena.resolve layout (.anc, 28) = some 21 ∧
      SystemPhysicalArena.resolve layout (.anc, 63) = some 56 := by decide +kernel

/-- Every original key resolves successfully, preserving the full ordered primitive list. -/
theorem all_actual_reads : ∀ check ∈ checks,
    check.atoms.mapM (SystemArenaPrimitive.resolveAtom layout) = some (atoms check) := by
  joint_arena_decide

/-- The independently read shared operands are exactly the relocated existing local operands. -/
theorem all_local_reads_agree : ∀ check ∈ checks,
    atoms check = (InjectionJointCertificate.atoms check).map
      (SystemArenaPrimitive.relocate (SystemPhysicalArena.localPlace layout check.ancilla)) := by
  joint_arena_decide

theorem all_atom_counts_preserved : ∀ check ∈ checks,
    (atoms check).length = check.atoms.length := by joint_arena_decide

theorem private_check_coordinates_distinct (left right : SystemKeyLayout.Key)
    (leftMember : left ∈ layout.checks) (rightMember : right ∈ layout.checks)
    (different : left ≠ right) :
    SystemPhysicalArena.localPlace layout left 15 ≠
      SystemPhysicalArena.localPlace layout right 15 := by
  have result := SystemPhysicalArena.distinct_check_coordinates layout
    leftMember rightMember different
  simpa only [arena_dimensions.1] using result

/-- A numeric local index cannot masquerade as an unknown original data address. -/
theorem unknown_data_refused :
    SystemArenaPrimitive.resolveAtom layout (.controlled 0 (.data, 7) (.anc, 22)) = none := by
  decide +kernel

/-- Factory workspace is outside this quantum-check arena, even though it was allocated earlier. -/
theorem factory_workspace_refused :
    SystemArenaPrimitive.resolveAtom layout (.phase (.anc, 7)) = none := by decide +kernel

theorem actual_alias_refused :
    SystemArenaPrimitive.resolveAtom layout (.controlled 2 (.anc, 22) (.anc, 22)) = none :=
  SystemArenaPrimitive.rejects_alias layout 2 (.anc, 22)

#verify_clean arena_dimensions
#verify_clean exact_block_and_carrier_coordinates
#verify_clean exact_private_check_coordinates
#verify_clean all_actual_reads
#verify_clean all_local_reads_agree
#verify_clean all_atom_counts_preserved
#verify_clean private_check_coordinates_distinct
#verify_clean unknown_data_refused
#verify_clean factory_workspace_refused
#verify_clean actual_alias_refused

end FormalRV.Examples.CompilerExport.InjectionJointArena
