import FormalRV.Compile.Preparation.KrausDiagram

/-! A physical reset discards four basis values; the encoded logical reset discards two.
The extra physical outcomes vanish only after restricting the input to its code space. -/

namespace FormalRV.Examples.CompilerExport.KrausDiagramControls

open FormalRV.Compile
open ObservedPreparationExecution
open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

noncomputable def column (ψ : Fin 2 → ℂ) (old : Fin 4) : Matrix (Fin 2) (Fin 4) ℂ :=
  fun i j ↦ if j = old then ψ i else 0

noncomputable abbrev physicalObserved (ψ : Fin 2 → ℂ) : Kraus (Fin 4) (Fin 2) :=
  ⟨4, column ψ⟩

noncomputable abbrev logicalObserved (ψ : Fin 2 → ℂ) : Kraus (Fin 4) (Fin 2) :=
  ⟨2, fun old ↦ column ψ (finProdFinEquiv (old, (0 : Fin 2)))⟩

noncomputable def codeProjector : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (fun i ↦ if i.val % 2 = 0 then 1 else 0)

theorem column_branch (ψ : Fin 2 → ℂ) (old : Fin 4) (ρ : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin 2) :
    (column ψ old * ρ * (column ψ old).conjTranspose) i j =
      ψ i * ρ old old * star (ψ j) := by
  simp [column, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul, apply_ite]

theorem physical_run (ψ : Fin 2 → ℂ) (ρ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    ((physicalObserved ψ).run ρ) i j =
      ∑ old : Fin 4, ψ i * ρ old old * star (ψ j) := by
  simp only [Kraus.run, Matrix.sum_apply, column_branch]

theorem logical_run (ψ : Fin 2 → ℂ) (ρ : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 2) :
    ((logicalObserved ψ).run ρ) i j =
      ∑ old : Fin 2, ψ i * ρ (finProdFinEquiv (old, (0 : Fin 2)))
        (finProdFinEquiv (old, (0 : Fin 2))) * star (ψ j) := by
  simp only [Kraus.run, Matrix.sum_apply, column_branch]

noncomputable def resetCertificate (ψ : Fin 2 → ℂ) :
    KrausDiagram.Certificate (physicalObserved ψ) (logicalObserved ψ) codeProjector where
  basis i j := by
    ext x y
    rw [physical_run, logical_run]
    simp [codeProjector, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Fin.sum_univ_succ, finProdFinEquiv]

theorem unequal_counts (ψ : Fin 2 → ℂ) :
    (physicalObserved ψ).count ≠ (logicalObserved ψ).count := by change (4 : Nat) ≠ 2; decide

theorem no_index_bijection (ψ : Fin 2 → ℂ) :
    ¬ Nonempty ((physicalObserved ψ).Equivalent (logicalObserved ψ)) := by
  rintro ⟨h⟩
  have hc := Fintype.card_congr h.index
  norm_num at hc

theorem encoded_reset_correct (ψ : Fin 2 → ℂ) (ρ : Matrix (Fin 4) (Fin 4) ℂ)
    (hρ : codeProjector * ρ * codeProjector.conjTranspose = ρ) :
    (physicalObserved ψ).run ρ = (logicalObserved ψ).run ρ :=
  (resetCertificate ψ).correct ρ hρ

theorem outside_code_requires_projection :
    ((physicalObserved ![(1 : ℂ), 0]).run (Matrix.single 1 1 1)) 0 0 = 1 ∧
      ((logicalObserved ![(1 : ℂ), 0]).run (Matrix.single 1 1 1)) 0 0 = 0 := by
  rw [physical_run, logical_run]
  norm_num [Fin.sum_univ_succ, Matrix.single_apply, finProdFinEquiv, Fin.ext_iff]
  decide +kernel

#verify_clean column_branch
#verify_clean physical_run
#verify_clean logical_run
#verify_clean resetCertificate
#verify_clean unequal_counts
#verify_clean no_index_bijection
#verify_clean encoded_reset_correct
#verify_clean outside_code_requires_projection

end FormalRV.Examples.CompilerExport.KrausDiagramControls



