import FormalRV.Descent.Passes.Observable.ObsError
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Observables on positive matrices

Two facts about the observables of `ObsError` that the synthesis bounds use: the trace of a
product of positive matrices is nonnegative, and an observable sees at most the trace of a
positive matrix.  They sit below the pass chain so that the word certificates
(`PauliQuat`, `ExactQuat`, `CliffordTChecks*`) do not depend on it.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework
open Matrix
open scoped ComplexOrder

/-! ## Observables on positive matrices -/

theorem trace_mul_psd {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  have h : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [h]
  exact hA.dotProduct_mulVec_nonneg _

variable {dim : Nat}

/-- ★ An observable sees at most the trace of a positive matrix. -/
theorem obs_trace_le {O σ : Square dim} (hO : Obs O) (hσ : σ.PosSemidef) :
    ‖(O * σ).trace‖ ≤ σ.trace.re := by
  have h1 := Complex.nonneg_iff.mp (trace_mul_psd hO.1 hσ)
  have h2 := Complex.nonneg_iff.mp (trace_mul_psd hO.2 hσ)
  have h0 := Complex.nonneg_iff.mp hσ.trace_nonneg
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, trace_sub, trace_add,
    Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im] at h1 h2
  have him : (O * σ).trace.im = 0 := by linarith [h1.2, h0.2]
  have hre : |(O * σ).trace.re| ≤ σ.trace.re := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← Complex.re_add_im ((O * σ).trace), him]
  simpa using hre

end FormalRV.Descent.Passes
