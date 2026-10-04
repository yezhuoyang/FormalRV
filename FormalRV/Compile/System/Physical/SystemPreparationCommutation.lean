import FormalRV.Compile.System.Physical.SystemPreparationPlan
import FormalRV.Compile.System.Physical.EncoderChannels

/-! Move a disjoint preparation channel through an encoder in the quantum proof only.
The equality uses the actual physical reset Kraus terms, retains arbitrary correlations and
input mass, and grants no permission to change timestamps or opaque-call footprints. -/
namespace FormalRV.Compile.SystemPreparationCommutation

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.QParamSpec.Hoare
open SystemPhysicalInstrument SystemControlled SignedEncoderTableau

theorem word_reset {n : Nat} (gs : List (Instruction n)) (q : Fin (n + 2))
    (outside : ∀ g ∈ gs, q ∉ EncoderChannels.operands g)
    (ρ : Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) :
    let U := chronologicalProduct (gs.map EncoderExecution.operator)
    resetAt q (U * ρ * Uᴴ) = U * resetAt q ρ * Uᴴ := by
  have h := EncoderChannels.word_channel_commute gs q outside resetTerms ρ
  simpa only [krausApply_cons, krausApply_nil, add_zero] using h.symm

theorem word_resets {n : Nat} (gs : List (Instruction n)) (qs : List (Fin (n + 2)))
    (outside : ∀ q ∈ qs, ∀ g ∈ gs, q ∉ EncoderChannels.operands g)
    (ρ : Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) :
    let U := chronologicalProduct (gs.map EncoderExecution.operator)
    resetWires qs (U * ρ * Uᴴ) = U * resetWires qs ρ * Uᴴ := by
  dsimp only
  induction qs generalizing ρ with
  | nil => rfl
  | cons q qs ih =>
    change resetWires qs (resetAt q (_ * ρ * _)) =
      _ * resetWires qs (resetAt q ρ) * _
    rw [word_reset gs q (outside q (by simp)),
      ih (fun j member ↦ outside j (by simp [member]))]

theorem gate_resets {n : Nat} (g : Instruction n) (qs : List (Fin (n + 2)))
    (outside : ∀ q ∈ qs, q ∉ EncoderChannels.operands g)
    (ρ : Matrix (Fin (2 ^ (n + 2))) (Fin (2 ^ (n + 2))) ℂ) :
    resetWires qs (EncoderExecution.operator g * ρ * (EncoderExecution.operator g)ᴴ) =
      EncoderExecution.operator g * resetWires qs ρ * (EncoderExecution.operator g)ᴴ := by
  have h := word_resets [g] qs (fun q member k present ↦ by
    rw [List.mem_singleton] at present
    subst k
    exact outside q member) ρ
  simpa only [List.map_cons, List.map_nil, chronologicalProduct, List.foldl_cons,
    List.foldl_nil, Matrix.mul_one] using h

#verify_clean word_reset
#verify_clean word_resets
#verify_clean gate_resets

end FormalRV.Compile.SystemPreparationCommutation
