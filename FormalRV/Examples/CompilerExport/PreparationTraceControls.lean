import FormalRV.Compile.Preparation.PreparationTrace

/-! A scaled delivery can be hidden by a scaled observation unless physical weights are checked. -/

namespace FormalRV.Examples.CompilerExport.PreparationTraceControls

open FormalRV.QParamPPM
open FormalRV.Compile
open PreparationExecution ObservedPreparationExecution PreparationTrace
open scoped BigOperators

set_option maxRecDepth 10000

noncomputable abbrev good : Carrier (Fin 2) .tState :=
  ⟨1, 2, (finProdFinEquiv : Fin 1 × Fin 2 ≃ Fin 2).symm,
    (1 : Matrix (Fin 2) (Fin 2) ℂ)⟩

noncomputable abbrev bad : Carrier (Fin 2) .tState :=
  { good with encoder := (2 : ℂ) • good.encoder }

noncomputable def observation (a : ℂ) : Kraus (Fin 2) (Fin 2) :=
  ⟨1, fun _ ↦ a • 1⟩

noncomputable def scale (a : ℂ) (K : Kraus (Fin 2) (Fin 2)) : Kraus (Fin 2) (Fin 2) :=
  ⟨K.count, fun i ↦ a • K.operator i⟩

theorem good_isometry : good.encoder.conjTranspose * good.encoder =
    (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  change (1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simp

theorem good_tracePreserving : TracePreserving (carrierKraus good) :=
  carrier_tracePreserving good good_isometry

theorem bad_not_isometry : bad.encoder.conjTranspose * bad.encoder ≠
    (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hb : bad.encoder.conjTranspose * bad.encoder =
      (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
    norm_num [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hb] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  norm_num at h00

theorem bad_kraus : carrierKraus bad = scale 2 (carrierKraus good) := by
  unfold carrierKraus scale
  congr 1
  funext old
  change (resetKraus (((2 : ℂ) • good.encoder).mulVec (ket .tState)) old).submatrix
    good.partition good.partition =
      (2 : ℂ) • (resetKraus (good.encoder.mulVec (ket .tState)) old).submatrix
        good.partition good.partition
  rw [Matrix.smul_mulVec]
  funext i j
  simp only [Matrix.submatrix_apply, resetKraus, Matrix.smul_apply, Pi.smul_apply]
  split <;> simp

theorem bad_operator (old : Fin 2) :
    (carrierKraus bad).operator old = (2 : ℂ) • (carrierKraus good).operator old := by
  change (resetKraus (((2 : ℂ) • good.encoder).mulVec (ket .tState)) old).submatrix
    good.partition good.partition =
      (2 : ℂ) • (resetKraus (good.encoder.mulVec (ket .tState)) old).submatrix
        good.partition good.partition
  rw [Matrix.smul_mulVec]
  funext i j
  simp only [Matrix.submatrix_apply, resetKraus, Matrix.smul_apply, Pi.smul_apply]
  split <;> simp

theorem gram_scale (a : ℂ) (K : Kraus (Fin 2) (Fin 2)) :
    gram (scale a K) = (star a * a) • gram K := by
  simp only [gram, scale, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Finset.smul_sum, mul_comm a (star a)] <;> rfl

theorem bad_gram : gram (carrierKraus bad) = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [bad_kraus, gram_scale, good_tracePreserving]
  norm_num

theorem bad_trace_quadruples (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (bad.targetChannel ρ) = 4 * Matrix.trace ρ := by
  rw [← carrierKraus_run, run_trace, bad_gram, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul]
  rfl

theorem scaled_observation_not_tracePreserving : ¬ TracePreserving (observation (1 / 2)) := by
  intro h
  have hg : gram (observation (1 / 2)) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (∑ _ : Fin 1, ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = _
    norm_num [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change gram (observation (1 / 2)) = 1 at h
  rw [hg] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  norm_num at h00

/-- The unnormalized service nevertheless satisfies the former finite observation diagram. -/
noncomputable def bad_diagram :
    ((observation (1 / 2)).compose (carrierKraus bad)).Equivalent
      ((carrierKraus good).compose (observation 1)) where
  index := Equiv.refl _
  exact old := by
    cases old using Fin.cases with
    | zero =>
        change ((1 / 2 : ℂ) • 1) * (carrierKraus bad).operator (0 : Fin 2) =
          (carrierKraus good).operator (0 : Fin 2) * ((1 : ℂ) • 1)
        rw [bad_operator]
        simp only [scale, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          one_smul, Matrix.mul_one]
        norm_num
    | succ old =>
        fin_cases old
        change ((1 / 2 : ℂ) • 1) * (carrierKraus bad).operator (1 : Fin 2) =
          (carrierKraus good).operator (1 : Fin 2) * ((1 : ℂ) • 1)
        rw [bad_operator]
        simp only [scale, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul,
          one_smul, Matrix.mul_one]
        norm_num

theorem bad_observed_equality (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (observation (1 / 2)).run (bad.targetChannel ρ) =
      (carrierKraus good).run ((observation 1).run ρ) := by
  simpa only [Kraus.run_compose, carrierKraus_run] using bad_diagram.correct ρ

#verify_clean good_isometry
#verify_clean good_tracePreserving
#verify_clean bad_not_isometry
#verify_clean bad_kraus
#verify_clean bad_operator
#verify_clean gram_scale
#verify_clean bad_gram
#verify_clean bad_trace_quadruples
#verify_clean scaled_observation_not_tracePreserving
#verify_clean bad_diagram
#verify_clean bad_observed_equality

end FormalRV.Examples.CompilerExport.PreparationTraceControls
