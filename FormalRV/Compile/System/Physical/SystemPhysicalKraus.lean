import FormalRV.Compile.System.Physical.SystemChannelFrame
import FormalRV.Compile.System.Physical.SystemResetCoverage

/-! The physical preparation channel packaged in the existing finite Kraus representation.
Composition is symbolic: proofs use run_compose and never enumerate a gadget's discarded
reset outcomes. This bridge permits local physical contracts to use the generic caller frame. -/
namespace FormalRV.Compile.SystemPhysicalKraus

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.QParamSpec.Hoare
open ObservedPreparationExecution SystemPhysicalInstrument PreparationExecution
open scoped Kronecker BigOperators

noncomputable def ofList {width : Nat} (ks : List (Square width)) :
    Kraus (Fin (2 ^ width)) (Fin (2 ^ width)) := ⟨ks.length, ks.get⟩

theorem ofList_run {width : Nat} (ks : List (Square width)) (ρ : DensityMat width) :
    (ofList ks).run ρ = krausApply ks ρ := by
  unfold Kraus.run ofList krausApply
  conv_rhs => rw [← List.ofFn_get ks, List.map_ofFn, List.sum_ofFn]
  rfl

noncomputable def singleton {P : Type*} (U : Matrix P P ℂ) : Kraus P P :=
  ⟨1, fun _ ↦ U⟩

theorem singleton_run {P : Type*} [Fintype P] (U ρ : Matrix P P ℂ) :
    (singleton U).run ρ = U * ρ * Uᴴ := by
  simp [Kraus.run, singleton]

noncomputable def reset {width : Nat} (q : Fin width) :
    Kraus (Fin (2 ^ width)) (Fin (2 ^ width)) :=
  ofList (resetTerms.map (pad_u width (width - q.val - 1)))

theorem reset_run {width : Nat} (q : Fin width) (ρ : DensityMat width) :
    (reset q).run ρ = resetAt q ρ := ofList_run _ _

noncomputable def resets {width : Nat} : List (Fin width) →
    Kraus (Fin (2 ^ width)) (Fin (2 ^ width))
  | [] => singleton 1
  | q :: qs => (resets qs).compose (reset q)

theorem resets_run {width : Nat} (qs : List (Fin width)) (ρ : DensityMat width) :
    (resets qs).run ρ = resetWires qs ρ := by
  induction qs generalizing ρ with
  | nil => simp [resets, singleton_run, resetWires]
  | cons q qs ih => rw [resets, Kraus.run_compose, reset_run, ih]; rfl

noncomputable def preparation {width : Nat} (qs : List (Fin width)) (U : Square width) :=
  (singleton U).compose (resets qs)

theorem preparation_run {width : Nat} (qs : List (Fin width)) (U : Square width)
    (ρ : DensityMat width) :
    (preparation qs U).run ρ = U * resetWires qs ρ * Uᴴ := by
  rw [preparation, Kraus.run_compose, singleton_run, resets_run]

theorem prepared {width : Nat} (qs : List (Fin width)) (U : Square width)
    (initializes : ∀ ρ, resetWires qs ρ = trace ρ • pureDensity (EncoderZeroState.state width))
    (ρ : DensityMat width) :
    (preparation qs U).run ρ =
      trace ρ • pureDensity (U *ᵥ EncoderZeroState.state width) := by
  rw [preparation_run, initializes, Matrix.mul_smul, Matrix.smul_mul,
    ← PreparationObservation.pureDensity_mulVec]

/-- The caller's complete reduced density survives local allocation and encoding. -/
theorem framed_prepared {S : Type*} [Fintype S] [DecidableEq S] {width : Nat}
    (qs : List (Fin width)) (U : Square width)
    (initializes : ∀ ρ, resetWires qs ρ = trace ρ • pureDensity (EncoderZeroState.state width))
    (ρ : Matrix (S × Fin (2 ^ width)) (S × Fin (2 ^ width)) ℂ) :
    (SystemChannelFrame.frame (preparation qs U)).run ρ =
      partialTrace ρ ⊗ₖ pureDensity (U *ᵥ EncoderZeroState.state width) := by
  rw [SystemChannelFrame.frame_run]
  exact SystemChannelFrame.replacement _ _ (prepared qs U initializes) ρ

#verify_clean ofList_run
#verify_clean singleton_run
#verify_clean reset_run
#verify_clean resets_run
#verify_clean preparation_run
#verify_clean prepared
#verify_clean framed_prepared

end FormalRV.Compile.SystemPhysicalKraus
