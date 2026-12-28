import FormalRV.Compile.Register.Signed.SignedPlacedDelivery
import FormalRV.Examples.CompilerExport.DynamicPreparationControls

/-! Generated subsystem layouts and quantum certificates, with arbitrary input matrices.
The controls protect selected-bit order and refusal of aliases; no custom quantum model is given. -/
namespace FormalRV.CompilerArtifactTests.GeneratedObservationControls

open FormalRV.Compile

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ports : Fin 2 → Fin (2 + 2) := ![3, 1]

theorem accepted : (LogicalSubsystem.generate ports).isSome = true := by
  apply (LogicalSubsystem.generate_complete ports).mpr
  decide +kernel

def receipt := (LogicalSubsystem.generate ports).get accepted

theorem actual_bits (h : Fin 4) (l : Fin 4) (i : Fin 2) :
    finFunctionFinEquiv.symm (receipt.split (h, l)) (ports i) =
      finFunctionFinEquiv.symm l i := receipt.bit h l i

theorem initial_recovers {P : Type*} [Fintype P] [DecidableEq P]
    (full : BlockEncoding.Certificate P (Fin 16)) (ρ : Matrix (Fin 4) (Fin 4) ℂ) :
    (receipt.observation full).run (EncodingIsometry.encodeDensity (receipt.initial full) ρ) = ρ :=
  receipt.initial_recovers full ρ

theorem output_trace {P : Type*} [Fintype P] [DecidableEq P]
    (full : BlockEncoding.Certificate P (Fin 16)) (ρ : Matrix P P ℂ)
    (h : ∀ A ∈ full.checks, A * ρ = ρ ∧ ρ * A.conjTranspose = ρ) :
    Matrix.trace ((receipt.observation full).run ρ) = Matrix.trace ρ := receipt.trace full ρ h

theorem alias_refused :
    (LogicalSubsystem.generate (active := 2) (hidden := 2) (fun _ ↦ 1)).isSome = false := by
  have hn : ¬ Function.Injective (fun _ : Fin 2 ↦ (1 : Fin (2 + 2))) := by decide +kernel
  exact Bool.eq_false_iff.mpr (fun h ↦ hn ((LogicalSubsystem.generate_complete _).mp h))

theorem empty_active_accepted :
    (LogicalSubsystem.generate (active := 0) (hidden := 3) Fin.elim0).isSome = true := by
  apply (LogicalSubsystem.generate_complete _).mpr
  intro i
  exact Fin.elim0 i

def cczWires : Fin 3 → Fin 4 := ![3, 1, 0]

def codeReceipt := (LogicalEncoderSearch.generate GuardedOverwriteModel.code).toOption.get
  (by decide +kernel)

theorem ccz_placed_accepted :
    (SignedPlacedDelivery.generate GuardedOverwriteModel.code .cczState 1 cczWires).isOk =
      true := by
  apply SignedPlacedDelivery.generate_complete _ _ _ _ codeReceipt.checked
    codeReceipt.rank.signed_consistent codeReceipt.rank.rank_correct (by decide +kernel)
  have h : Function.Injective (cczWires : Fin 3 → Fin 4) := by decide +kernel
  exact h

theorem ccz_alias_refused :
    (SignedPlacedDelivery.generate GuardedOverwriteModel.code .cczState 1
      (fun _ ↦ 0)).isOk = false := by
  cases h : SignedPlacedDelivery.generate GuardedOverwriteModel.code .cczState 1
      (fun _ ↦ 0) with
  | error _ => rfl
  | ok c =>
    have hn : ¬ Function.Injective (fun _ : Fin 3 ↦ (0 : Fin 4)) := by decide +kernel
    exact False.elim (hn c.layout.injective)

#verify_clean accepted
#verify_clean actual_bits
#verify_clean initial_recovers
#verify_clean output_trace
#verify_clean alias_refused
#verify_clean empty_active_accepted
#verify_clean ccz_placed_accepted
#verify_clean ccz_alias_refused

end FormalRV.CompilerArtifactTests.GeneratedObservationControls
