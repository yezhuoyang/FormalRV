import FormalRV.Compile.Register.Logical.LogicalSubsystemObservation
import FormalRV.Compile.Register.Logical.LogicalSubsystemReset
import FormalRV.Compile.Register.Partial.PartialLogicalShadowObservation

/-! Different spectator completions must give the same observation. Sparse source holes
have their own proof-only zero slots, while existing physical bindings keep their coordinates. -/
namespace FormalRV.CompilerArtifactTests.LogicalSubsystemObservationControls

open FormalRV.Compile

def ports : Fin 2 → Fin (2 + 2) := ![3, 1]

def first : LogicalSubsystem.Certificate ports :=
  ⟨Equiv.swap 0 3, by decide +kernel⟩

def second : LogicalSubsystem.Certificate ports :=
  ⟨(Equiv.swap 2 3).trans (Equiv.swap 0 3), by decide +kernel⟩

theorem different_spectators : first.permutation 2 ≠ second.permutation 2 := by decide +kernel

theorem same_observation {P : Type*} [Fintype P] [DecidableEq P]
    (full : BlockEncoding.Certificate P (Fin 16)) (ρ : Matrix P P ℂ) :
    (first.observation full).run ρ = (second.observation full).run ρ :=
  LogicalSubsystemObservation.observation first second full ρ

theorem same_reset (ψ : Fin 4 → ℂ) (ρ : Matrix (Fin 16) (Fin 16) ℂ) :
    EncodedBlockReset.resetAlong first.split.symm ψ ρ =
      EncodedBlockReset.resetAlong second.split.symm ψ ρ :=
  LogicalSubsystemReset.independent first second ψ ρ

def sparse : Fin 10 → Option (Fin 3) := fun i ↦
  if i = 0 then some 2 else if i = 9 then some 0 else none

def sparseReceipt : PartialLogicalLayout.Certificate sparse := ⟨by decide +kernel⟩

theorem shadow_order : (List.finRange 10).map (fun i ↦
    (PartialLogicalShadow.selection sparse i).val) = [2, 4, 5, 6, 7, 8, 9, 10, 11, 0] := by
  decide +kernel

theorem fresh_disjoint (i : Fin 10) :
    PartialLogicalShadow.selection sparse i ≠ (1 : Fin 3).castAdd 10 :=
  PartialLogicalShadow.fresh_disjoint sparse 1 (by decide +kernel) i

theorem missing_slot_zero (state : Fin 8) :
    finFunctionFinEquiv.symm (PartialLogicalShadow.basis (sourceWidth := 10) state)
      (PartialLogicalShadow.selection sparse 1) = 0 :=
  PartialLogicalShadow.basis_bit sparse state 1

theorem sparse_quantum_observation (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    PartialLogicalShadowObservation.observe sparseReceipt
        (PartialLogicalShadowObservation.extend ρ) =
      PartialLogicalReduction.run sparseReceipt ρ :=
  PartialLogicalShadowObservation.correct sparseReceipt ρ

#verify_clean first
#verify_clean second
#verify_clean different_spectators
#verify_clean same_observation
#verify_clean same_reset
#verify_clean sparseReceipt
#verify_clean shadow_order
#verify_clean fresh_disjoint
#verify_clean missing_slot_zero
#verify_clean sparse_quantum_observation

end FormalRV.CompilerArtifactTests.LogicalSubsystemObservationControls
