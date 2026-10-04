import FormalRV.Compile.System.Protocol.SystemSurgeryQuantum

/-!
Move a check's private ancilla past arbitrary spectator registers. These are coordinate and
operator identities for the existing controlled-check and parity-check branches. Preparation,
readout and discard use the same selected coordinate. The retained input matrix is arbitrary,
including entanglement between the original targets and every spectator.

No instruction interpreter or resource transition is added here. The caller must supply the
actual primitive-product equality and the physical placement, and separately justify reset,
readout, lifetime and record contracts on the same trace.
-/

namespace FormalRV.Compile.SystemCheckSpectators

open Matrix FormalRV.PauliRotation
open FormalRV.QEC.Semantics.CanonicalSurgery FormalRV.QEC.Semantics.Instr
open FormalRV.QEC.Circuit (MeasBasis)
open SystemControlled SystemSurgeryQuantum
open scoped Kronecker

variable {d s l a : Type*}
variable [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]
variable [Fintype l] [DecidableEq l] [Fintype a] [DecidableEq a]

/-- Group every retained register first and put only the selected check wire last. -/
def regroup (d s : Type*) : (d × s) × Fin 2 ≃ (d × Fin 2) × s where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same local basis and ambient placement, now viewed as retained registers plus check. -/
def placement (localBasis : d × Fin 2 ≃ l) (ambientBasis : l × s ≃ a) :
    (d × s) × Fin 2 ≃ a :=
  (regroup d s).trans ((localBasis.prodCongr (Equiv.refl s)).trans ambientBasis)

omit [Fintype d] [DecidableEq d] [Fintype s] [DecidableEq s]
  [Fintype l] [DecidableEq l] [Fintype a] [DecidableEq a] in
theorem placement_apply (localBasis : d × Fin 2 ≃ l) (ambientBasis : l × s ≃ a)
    (i : d) (spectator : s) (check : Fin 2) :
    placement localBasis ambientBasis ((i, spectator), check) =
      ambientBasis (localBasis (i, check), spectator) := rfl

omit [Fintype d] [DecidableEq d] [Fintype s] in
/-- The spectator identity moves across the selected check without changing scalar phases. -/
theorem regroup_tensor (P : Matrix d d ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (regroup d s).symm (regroup d s).symm
        ((P ⊗ₖ C) ⊗ₖ (1 : Matrix s s ℂ)) = (P ⊗ₖ (1 : Matrix s s ℂ)) ⊗ₖ C := by
  ext ⟨⟨i, x⟩, c⟩ ⟨⟨j, y⟩, e⟩
  change P i j * C c e * (1 : Matrix s s ℂ) x y =
    P i j * (1 : Matrix s s ℂ) x y * C c e
  ring

theorem regroup_controlled (P : Matrix d d ℂ) :
    Matrix.reindex (regroup d s).symm (regroup d s).symm
        (controlledCheck P ⊗ₖ (1 : Matrix s s ℂ)) =
      controlledCheck (P ⊗ₖ (1 : Matrix s s ℂ)) := by
  change Matrix.reindexAlgEquiv ℂ ℂ (regroup d s).symm _ = _
  simp only [controlledCheck, Matrix.add_kronecker, map_add,
    Matrix.reindexAlgEquiv_apply, regroup_tensor,
    Matrix.one_kronecker_one]

theorem regroup_parity (P : Matrix d d ℂ) :
    Matrix.reindex (regroup d s).symm (regroup d s).symm
        (targetParity P ⊗ₖ (1 : Matrix s s ℂ)) =
      targetParity (P ⊗ₖ (1 : Matrix s s ℂ)) := by
  change Matrix.reindexAlgEquiv ℂ ℂ (regroup d s).symm _ = _
  simp only [targetParity_eq, Matrix.add_kronecker, map_add,
    Matrix.reindexAlgEquiv_apply, regroup_tensor,
    Matrix.one_kronecker_one]

omit [Fintype d] [DecidableEq d] [Fintype s] [Fintype l] [DecidableEq l]
  [Fintype a] [DecidableEq a] in
/-- Undoing the full placement agrees with undoing the local basis before regrouping. -/
theorem unplace_padded (localBasis : d × Fin 2 ≃ l) (ambientBasis : l × s ≃ a)
    (U : Matrix l l ℂ) :
    Matrix.reindex (placement localBasis ambientBasis).symm
        (placement localBasis ambientBasis).symm
        (Matrix.reindex ambientBasis ambientBasis (U ⊗ₖ (1 : Matrix s s ℂ))) =
      Matrix.reindex (regroup d s).symm (regroup d s).symm
        ((Matrix.reindex localBasis.symm localBasis.symm U) ⊗ₖ (1 : Matrix s s ℂ)) := by
  ext ⟨⟨i, x⟩, c⟩ ⟨⟨j, y⟩, e⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, placement, regroup]

omit [Fintype l] [DecidableEq l] [Fintype a] [DecidableEq a] in
/-- Both recognized check orientations retain their exact operator on entangled spectators. -/
theorem placed_check (localBasis : d × Fin 2 ≃ l) (ambientBasis : l × s ≃ a)
    (basis : MeasBasis) (U : Matrix l l ℂ) (P : Matrix d d ℂ)
    (actual : Matrix.reindex localBasis.symm localBasis.symm U =
      (match basis with | .x => controlledCheck | .z => targetParity) P) :
    Matrix.reindex (placement localBasis ambientBasis).symm
        (placement localBasis ambientBasis).symm
        (Matrix.reindex ambientBasis ambientBasis (U ⊗ₖ (1 : Matrix s s ℂ))) =
      (match basis with | .x => controlledCheck | .z => targetParity)
        (P ⊗ₖ (1 : Matrix s s ℂ)) := by
  rw [unplace_padded, actual]
  cases basis with
  | x => exact regroup_controlled (s := s) P
  | z => exact regroup_parity (s := s) P

/-- Basis transport of conjugation and readout is exact for any incoming ambient matrix. -/
theorem unplace_conjugation (e : (d × s) × Fin 2 ≃ a)
    (M U ρ : Matrix a a ℂ) :
    Matrix.reindex e.symm e.symm (M * (U * ρ * Uᴴ) * M) =
      Matrix.reindex e.symm e.symm M *
        (Matrix.reindex e.symm e.symm U * Matrix.reindex e.symm e.symm ρ *
          (Matrix.reindex e.symm e.symm U)ᴴ) * Matrix.reindex e.symm e.symm M := by
  change Matrix.reindexAlgEquiv ℂ ℂ e.symm _ = _
  simp only [map_mul, Matrix.reindexAlgEquiv_apply, Matrix.conjTranspose_reindex]

omit [Fintype l] [DecidableEq l] in
/-- Preparation, actual primitive product, readout and discard share the same check slot. -/
theorem placed_branch (localBasis : d × Fin 2 ≃ l) (ambientBasis : l × s ≃ a)
    (basis : MeasBasis) (U : Matrix l l ℂ) (P : Matrix d d ℂ)
    (actual : Matrix.reindex localBasis.symm localBasis.symm U =
      (match basis with | .x => controlledCheck | .z => targetParity) P)
    (hermitian : Pᴴ = P) (ρ : Matrix (d × s) (d × s) ℂ) (b : Bool) :
    let e := placement localBasis ambientBasis
    let V := Matrix.reindex ambientBasis ambientBasis (U ⊗ₖ (1 : Matrix s s ℂ))
    let prepared := Matrix.reindex e e (ρ ⊗ₖ preparation basis)
    let M := Matrix.reindex e e ((1 : Matrix (d × s) (d × s) ℂ) ⊗ₖ readout basis b)
    discardAncilla (Matrix.reindex e.symm e.symm (M * (V * prepared * Vᴴ) * M)) =
      projHalf (P ⊗ₖ (1 : Matrix s s ℂ)) b * ρ *
        projHalf (P ⊗ₖ (1 : Matrix s s ℂ)) b := by
  dsimp only
  rw [unplace_conjugation, placed_check localBasis ambientBasis basis U P actual]
  simp only [Matrix.reindex_apply, Matrix.submatrix_submatrix, Equiv.symm_symm,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]
  have extendedHermitian : (P ⊗ₖ (1 : Matrix s s ℂ))ᴴ = P ⊗ₖ (1 : Matrix s s ℂ) := by
    simp only [Matrix.conjTranspose_kronecker, hermitian, Matrix.conjTranspose_one]
  cases basis with
  | x =>
      simp only [preparation, readout, reset_hadamard_plus]
      exact extractCheck_eq _ ρ extendedHermitian b
  | z => exact extractParity_eq _ ρ extendedHermitian b

#verify_clean placement_apply
#verify_clean regroup_tensor
#verify_clean regroup_controlled
#verify_clean regroup_parity
#verify_clean unplace_padded
#verify_clean placed_check
#verify_clean unplace_conjugation
#verify_clean placed_branch

end FormalRV.Compile.SystemCheckSpectators
