import FormalRV.Audit.Semantic.Shared.Readout.Fourier.QftPhases
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Prepared amplitudes

`hadS n = (√2/2)^n`, the amplitude of `n` Hadamard-prepared wires (`hadS_mul_star`: times its
conjugate it is `2^(−n)`); `topB4`, the amplitude after the top row's preparation; and `iqftK`, the
inverse QFT's coefficient on the exponent band's word, in terms of `ph` and `revN`. The recycled
readout and GidneyEkera2021's full-state top row state their branch amplitudes with them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open Matrix

/-! ### The band on a clear background -/

noncomputable def hadS (n : Nat) : ℂ := (Real.sqrt 2 / 2 : ℂ) ^ n

/-- the amplitude is real: times its conjugate it is `2^(−n)` -/
theorem hadS_mul_star (n : Nat) : hadS n * star (hadS n) = (1 / 2 : ℂ) ^ n := by
  have hs : star (Real.sqrt 2 / 2 : ℂ) = (Real.sqrt 2 / 2 : ℂ) := by simp [Complex.conj_ofReal]
  unfold hadS
  rw [star_pow, hs, ← mul_pow]
  congr 1
  rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

#verify_clean hadS_mul_star

/-- the prepared amplitude -/
noncomputable def topB4 (cm n : Nat) : ℂ := hadS cm * hadS cm * hadS n

open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.CorpusShor.QftInv

/-- the inverse QFT's coefficient, read from the exponent band's word `x` -/
noncomputable def iqftK (w nA M x v : Nat) : ℂ :=
  (Real.sqrt 2 / 2 : ℂ) ^ (M * w) * (ph (v % 2 ^ nA * revN nA (x % 2 ^ nA)) nA *
    ph (v / 2 ^ nA * revN (M * w - nA) (x / 2 ^ nA)) (M * w - nA))

end GEFullStatePilot
