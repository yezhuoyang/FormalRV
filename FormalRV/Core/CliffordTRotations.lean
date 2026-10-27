import FormalRV.Core.UnitarySem

/-!
# Exact Clifford+T synthesis of the π/4-multiple z-rotations

This module is the rotation layer of compiling QPE to Clifford+T. It proves the phase-composition law for
z-rotations `R_z(λ) = diag(1, e^{iλ})` (`rotation_zz_diag`, `rotation_zz_mul`, `rotation_zz_pow`) and hence
`tPow_eq_rotation`, `T^k = R_z(k·π/4)`; with the QFT phase rotation `qftRot k = R_z(2π/2^k)` this gives the
exact cases `qftRot_one_eq_TPow4` (`R_1 = Z = T⁴`), `qftRot_two_eq_TSq` (`R_2 = S = T²`) and
`qftRot_three_eq_T`. It defines `IsCliffordT`, the predicate that a `BaseUCom` is built from
`{H, S, T, S†, T†, I}` and `CNOT`. The existence of a Clifford+T approximation for off-lattice rotations
(the Solovay–Kitaev contract) is not axiomatized: `FormalRV.Core.ApproxQFT` drops those rotations and derives
the resulting error.
-/

namespace FormalRV.Framework.CliffordTRotations

open Complex
open FormalRV.Framework
open FormalRV.Framework.BaseUCom

/-! ## §1. `R_z(λ) = diag(1, e^{iλ})`. -/

theorem rotation_zz_diag (lam : ℝ) :
    rotation 0 0 lam = !![1, 0; 0, Complex.exp (lam * I)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.cos_zero, Real.sin_zero]

/-! ## §2. Phase composition: `R_z(a)·R_z(b) = R_z(a+b)`. -/

theorem rotation_zz_mul (a b : ℝ) :
    rotation 0 0 a * rotation 0 0 b = rotation 0 0 (a + b) := by
  rw [rotation_zz_diag, rotation_zz_diag, rotation_zz_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, ← add_mul,
          Complex.ofReal_add]

/-! ## §3. Exact synthesis: `T^k = R_z(k·π/4)`. -/

theorem rotation_zz_pow (lam : ℝ) (k : ℕ) :
    (rotation 0 0 lam) ^ k = rotation 0 0 (k * lam) := by
  induction k with
  | zero =>
      simp [rotation_zz_diag, Matrix.one_fin_two]
  | succ n ih =>
      rw [pow_succ, ih, rotation_zz_mul]
      congr 1
      push_cast; ring

/-- **Exact Clifford+T synthesis of a `π/4`-multiple z-rotation:** `k`
    applications of the `T` gate (`R_z(π/4)`) realise `R_z(k·π/4)`
    exactly. -/
theorem tPow_eq_rotation (k : ℕ) :
    (rotation 0 0 (Real.pi / 4)) ^ k = rotation 0 0 (k * (Real.pi / 4)) :=
  rotation_zz_pow (Real.pi / 4) k

/-! ## §4. The QFT's exact controlled rotations.

    `R_k := diag(1, e^{2πi/2^k})`.  `R_1 = Z = T⁴`, `R_2 = S = T²`,
    `R_3 = T = T¹` — all exactly Clifford+T via `tPow_eq_rotation`. -/

/-- The QFT phase rotation `R_k = diag(1, e^{2πi/2^k}) = R_z(2π/2^k)`. -/
noncomputable def qftRot (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotation 0 0 (2 * Real.pi / 2 ^ k)

/-- `R_3 = T` (one `T` gate). -/
theorem qftRot_three_eq_T : qftRot 3 = rotation 0 0 (Real.pi / 4) := by
  unfold qftRot
  congr 1
  ring

/-- `R_2 = S = T²`. -/
theorem qftRot_two_eq_TSq :
    qftRot 2 = (rotation 0 0 (Real.pi / 4)) ^ 2 := by
  rw [tPow_eq_rotation]
  unfold qftRot
  congr 1
  push_cast; ring

/-- `R_1 = Z = T⁴`. -/
theorem qftRot_one_eq_TPow4 :
    qftRot 1 = (rotation 0 0 (Real.pi / 4)) ^ 4 := by
  rw [tPow_eq_rotation]
  unfold qftRot
  congr 1
  push_cast; ring

/-! ## §5. Clifford+T circuits and the Solovay–Kitaev contract. -/

/-- A `BaseUCom` is a Clifford+T circuit: composed from the single-qubit
    Clifford+T gates `{H, S, T, S†, T†}` and `CNOT`. -/
inductive IsCliffordT : {dim : Nat} → BaseUCom dim → Prop
  | seq {dim : Nat} {c₁ c₂ : BaseUCom dim} :
      IsCliffordT c₁ → IsCliffordT c₂ → IsCliffordT (UCom.seq c₁ c₂)
  | gate1 {dim : Nat} {u : BaseUnitary 1} {n : Nat}
      (h : u = U_H ∨ u = U_S ∨ u = U_T ∨ u = U_SDAG ∨ u = U_TDAG ∨ u = U_I) :
      IsCliffordT (UCom.app1 u n : BaseUCom dim)
  | cnot {dim : Nat} {m n : Nat} :
      IsCliffordT (UCom.app2 BaseUnitary.CNOT m n : BaseUCom dim)

-- NOTE.  We deliberately do NOT axiomatise the existence of a Clifford+T
-- approximation for the off-lattice rotations (the Solovay–Kitaev
-- "∃ circuit ε-close to R_z(θ)" contract).  Per the project's no-implicit-
-- existence rule, the approximation is built CONSTRUCTIVELY instead: the
-- approximate-QFT in `FormalRV.Core.ApproxQFT` drops the off-lattice
-- rotations and DERIVES the resulting error (`dropRotationError_le`).  The
-- only rotations actually emitted are `Z, S, T` — exactly Clifford+T.

/-- The exact rotations need no approximation at all: `R_z(k·π/4)` is
    `T^k` exactly (`ε = 0`).  Off the `(π/4)·ℤ` lattice the approximate-QFT
    drop (`ApproxQFT`) supplies a constructive, error-bounded
    Clifford+T circuit. -/
theorem exact_rotation_no_approx (k : ℕ) :
    (rotation 0 0 (Real.pi / 4)) ^ k = rotation 0 0 (k * (Real.pi / 4)) :=
  tPow_eq_rotation k

end FormalRV.Framework.CliffordTRotations
