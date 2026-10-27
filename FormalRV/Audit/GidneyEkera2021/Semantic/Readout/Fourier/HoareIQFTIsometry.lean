import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Core.UComUnitary
import FormalRV.QFT.IQFTRecursiveArbitrary
import FormalRV.Examples.Lookup.SegCohGeneric

/-!
# The source IQFT matrix is an isometry

This module proves that the source IQFT matrix preserves the arithmetic error bound: the ascending
product, rung and stage matrices are isometries (`ascMat_isometry`, `rungMat_isometry`,
`stageMat_isometry`), and so is the composed matrix `giqftMat` (`giqftMat_isometry`).
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.HoareIQFTIsometry

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.CorpusShor.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Examples.Lookup.SegCohGeneric
open FormalRV.QParamSpec.Basis (σx_conjTranspose)

/-- Composition for the existing source matrix fold. -/
theorem ascMat_isometry {dim : Nat} (cell : Nat → Square dim) (n : Nat)
    (h : ∀ k < n, (cell k).conjTranspose * cell k = 1) :
    (ascMat cell n).conjTranspose * ascMat cell n = 1 := by
  induction n with
  | zero => simp only [ascMat_zero, Matrix.conjTranspose_one, Matrix.one_mul]
  | succ n ih =>
    rw [ascMat_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cell n).conjTranspose, h n (by omega), Matrix.one_mul]
    exact ih (fun k hk => h k (by omega))

theorem rungMat_isometry (dim base i s : Nat) (hi : base + i < dim) (hs : s < i) :
    (rungMat dim base i s).conjTranspose * rungMat dim base i s = 1 := by
  apply uc_eval_unitary_of_wellTyped
  exact FormalRV.SQIRPort.controlled_Rz_well_typed _ _ _ (by omega) hi (by omega)

theorem stageMat_isometry (dim base i : Nat) (hi : base + i < dim) :
    (stageMat dim base i).conjTranspose * stageMat dim base i = 1 := by
  unfold stageMat
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (uc_eval (BaseUCom.H (base + i) : BaseUCom dim)).conjTranspose,
    uc_eval_unitary_of_wellTyped (BaseUCom.H (base + i) : BaseUCom dim) (.app1 hi),
    Matrix.one_mul]
  exact ascMat_isometry _ i (fun s hs => rungMat_isometry dim base i s hi hs)

/-- Both source ladders fit the actual exponent interval, so the parsed IQFT is
the shared isometry required by the maintained event-distance theorem. -/
theorem giqftMat_isometry (dim we EW mults nA : Nat)
    (hwe : 0 < we) (hna : 0 < nA) (hmod : nA % we = 0)
    (hlt : nA < mults * we) (hhi : mults * we - nA ≤ nA)
    (hfit : EW + mults * we ≤ dim) :
    (giqftMat dim we EW mults nA).conjTranspose * giqftMat dim we EW mults nA = 1 := by
  rw [giqft_mat_splits dim we EW mults nA hwe hna hmod hlt hhi,
    Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (ascMat (stageMat dim (EW + nA)) (mults * we - nA)).conjTranspose,
    ascMat_isometry _ _ (fun i hi => stageMat_isometry dim (EW + nA) i (by omega)),
    Matrix.one_mul]
  exact ascMat_isometry _ _ (fun i hi => stageMat_isometry dim EW i (by omega))

#verify_clean ascMat_isometry
#verify_clean rungMat_isometry
#verify_clean stageMat_isometry
#verify_clean giqftMat_isometry

end FormalRV.Audit.GidneyEkera2021.HoareIQFTIsometry
