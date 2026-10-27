import FormalRV.Descent.Passes.Observable.ObsBasic
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quaternions of an anticommuting Pauli pair, and the error of one rotation for another

Two anticommuting Hermitian involutions `P`, `Q` generate the quaternion units
`E₁ = −iP`, `E₂ = −iQ`, `E₃ = −iY`, with `Y = iQP`.  Every Pauli rotation about `P`, `Q` or `Y` is
the image `qm u` of a unit quaternion `u`, and products of rotations are Hamilton products
(`qm_mul`).  So a Clifford+T word on the pair has an exactly computable quaternion.

`conj_bound`: two unit quaternions `u`, `v` whose inner product has `1 − ⟨u,v⟩² ≤ η` give
conjugation channels that no observable tells apart by more than `(2η + tη + 1/t)·tr ρ`, for any
`t > 0` (choose `t ≈ 1/√η`).  The proof is a Loewner-order decomposition; it uses no operator norm.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes.PauliQuat

open FormalRV.Framework
open FormalRV.Descent.Passes (Obs obs_conj obs_trace_le trace_mul_conj)
open FormalRV.PauliRotation (rotOf)
open Matrix
open scoped ComplexOrder

/-! ## Real quaternions -/

/-- A real quaternion `a + b·i + c·j + d·k`. -/
@[ext] structure Quat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Quat

/-- The Hamilton product. -/
def mul (u v : Quat) : Quat :=
  ⟨u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d,
   u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c,
   u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b,
   u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a⟩

def conj (u : Quat) : Quat := ⟨u.a, -u.b, -u.c, -u.d⟩

def normSq (u : Quat) : ℝ := u.a ^ 2 + u.b ^ 2 + u.c ^ 2 + u.d ^ 2

def one : Quat := ⟨1, 0, 0, 0⟩

/-- The real part of `conj v * u`, the inner product. -/
def dot (u v : Quat) : ℝ := u.a * v.a + u.b * v.b + u.c * v.c + u.d * v.d

theorem mul_assoc (u v w : Quat) : mul (mul u v) w = mul u (mul v w) := by
  ext <;> simp only [mul] <;> ring

theorem normSq_mul (u v : Quat) : normSq (mul u v) = normSq u * normSq v := by
  simp only [normSq, mul]; ring

theorem mul_conj (u : Quat) : mul u (conj u) = ⟨normSq u, 0, 0, 0⟩ := by
  ext <;> simp only [mul, conj, normSq] <;> ring

theorem conj_mul (u : Quat) : mul (conj u) u = ⟨normSq u, 0, 0, 0⟩ := by
  ext <;> simp only [mul, conj, normSq] <;> ring

theorem normSq_conj (u : Quat) : normSq (conj u) = normSq u := by
  simp only [normSq, conj]; ring

theorem conj_mul_a (u v : Quat) : (mul (conj v) u).a = dot u v := by
  simp only [mul, conj, dot]; ring

end Quat

/-! ## The pair and its units -/

/-- Two anticommuting Hermitian involutions. -/
structure Pair (dim : Nat) where
  P : Square dim
  Q : Square dim
  hP : Pᴴ = P
  hQ : Qᴴ = Q
  PP : P * P = 1
  QQ : Q * Q = 1
  anti : P * Q = -(Q * P)

namespace Pair

variable {dim : Nat} (X : Pair dim)

/-- The third Pauli of the pair, `i·Q·P`. -/
noncomputable def Y : Square dim := Complex.I • (X.Q * X.P)

noncomputable def E1 : Square dim := (-Complex.I) • X.P
noncomputable def E2 : Square dim := (-Complex.I) • X.Q
noncomputable def E3 : Square dim := (-Complex.I) • X.Y

theorem QPQ : X.Q * X.P * X.Q = -X.P := by
  rw [Matrix.mul_assoc, X.anti, Matrix.mul_neg, ← Matrix.mul_assoc, X.QQ, Matrix.one_mul]

theorem PQP : X.P * X.Q * X.P = -X.Q := by
  rw [X.anti, Matrix.neg_mul, Matrix.mul_assoc, X.PP, Matrix.mul_one]

theorem hY : X.Yᴴ = X.Y := by
  unfold Y
  rw [conjTranspose_smul, conjTranspose_mul, X.hP, X.hQ, X.anti]
  ext i j; simp

theorem E1E1 : X.E1 * X.E1 = -1 := by
  simp only [E1, smul_mul_smul_comm, X.PP]; simp

theorem E2E2 : X.E2 * X.E2 = -1 := by
  simp only [E2, smul_mul_smul_comm, X.QQ]; simp

theorem YY : X.Y * X.Y = 1 := by
  simp only [Y, smul_mul_smul_comm]
  have : X.Q * X.P * (X.Q * X.P) = -1 := by
    rw [← Matrix.mul_assoc, X.QPQ, Matrix.neg_mul, X.PP]
  rw [this]; ext i j; simp

theorem E3E3 : X.E3 * X.E3 = -1 := by
  simp only [E3, smul_mul_smul_comm, X.YY]; simp

theorem E1E2 : X.E1 * X.E2 = X.E3 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, X.anti, smul_smul]
  ext i j; simp [Complex.ext_iff]

theorem E2E1 : X.E2 * X.E1 = -X.E3 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, smul_smul]
  rw [← neg_smul]; congr 1; simp [Complex.ext_iff]

theorem E2E3 : X.E2 * X.E3 = X.E1 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, smul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
    X.QQ, Matrix.one_mul]
  congr 1; simp [Complex.ext_iff]

theorem E3E2 : X.E3 * X.E2 = -X.E1 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, smul_smul, Matrix.smul_mul, X.QPQ]
  simp only [smul_neg, ← neg_smul]; congr 1; simp [Complex.ext_iff]

theorem E3E1 : X.E3 * X.E1 = X.E2 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, smul_smul, Matrix.mul_assoc, X.PP,
    Matrix.mul_one]
  congr 1; simp [Complex.ext_iff]

theorem E1E3 : X.E1 * X.E3 = -X.E2 := by
  simp only [E1, E2, E3, Y, smul_mul_smul_comm, smul_smul, ← Matrix.mul_assoc, X.PQP]
  simp only [smul_neg, ← neg_smul]; congr 1; simp [Complex.ext_iff]

theorem P_Q : X.P * X.Q = Complex.I • X.Y := by
  simp only [Y, smul_smul, X.anti]; ext i j; simp [Complex.I_mul_I]

theorem Q_P : X.Q * X.P = -(Complex.I • X.Y) := by
  simp only [Y, smul_smul]; ext i j; simp [Complex.I_mul_I]

theorem P_Y : X.P * X.Y = -(Complex.I • X.Q) := by
  simp only [Y, Matrix.mul_smul, ← Matrix.mul_assoc, X.PQP]; ext i j; simp

theorem Y_P : X.Y * X.P = Complex.I • X.Q := by
  simp only [Y, Matrix.smul_mul, Matrix.mul_assoc, X.PP, Matrix.mul_one]

theorem Q_Y : X.Q * X.Y = Complex.I • X.P := by
  simp only [Y, Matrix.mul_smul, ← Matrix.mul_assoc, X.QQ, Matrix.one_mul]

theorem Y_Q : X.Y * X.Q = -(Complex.I • X.P) := by
  simp only [Y, Matrix.smul_mul, X.QPQ]; ext i j; simp

/-- The matrix of a quaternion. -/
noncomputable def qm (u : Quat) : Square dim :=
  (u.a : ℂ) • 1 + (u.b : ℂ) • X.E1 + (u.c : ℂ) • X.E2 + (u.d : ℂ) • X.E3

/-- ★ **Matrices multiply as quaternions.** -/
theorem qm_mul (u v : Quat) : X.qm u * X.qm v = X.qm (Quat.mul u v) := by
  simp only [qm, Quat.mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, X.E1E1, X.E2E2, X.E3E3, X.E1E2, X.E2E1, X.E2E3,
    X.E3E2, X.E3E1, X.E1E3]
  push_cast
  module

theorem E1_ct : X.E1ᴴ = -X.E1 := by
  simp [E1, conjTranspose_smul, X.hP]

theorem E2_ct : X.E2ᴴ = -X.E2 := by
  simp [E2, conjTranspose_smul, X.hQ]

theorem E3_ct : X.E3ᴴ = -X.E3 := by
  simp [E3, conjTranspose_smul, X.hY]

theorem qm_ct (u : Quat) : (X.qm u)ᴴ = X.qm (Quat.conj u) := by
  simp only [qm, Quat.conj, conjTranspose_add, conjTranspose_smul, conjTranspose_one, X.E1_ct,
    X.E2_ct, X.E3_ct, Complex.star_def, Complex.conj_ofReal]
  push_cast
  module

theorem qm_one_eq : X.qm ⟨1, 0, 0, 0⟩ = 1 := by
  simp [qm]

theorem qm_real (r : ℝ) : X.qm ⟨r, 0, 0, 0⟩ = (r : ℂ) • 1 := by
  simp [qm]

/-- A unit quaternion's matrix is unitary. -/
theorem qm_unitary {u : Quat} (hu : Quat.normSq u = 1) : (X.qm u)ᴴ * X.qm u = 1 := by
  rw [qm_ct, qm_mul, Quat.conj_mul, hu, qm_one_eq]

theorem qm_unitary' {u : Quat} (hu : Quat.normSq u = 1) : X.qm u * (X.qm u)ᴴ = 1 := by
  rw [qm_ct, qm_mul, Quat.mul_conj, hu, qm_one_eq]

/-! ## Rotations are quaternions -/

theorem rot_P (θ : ℝ) : rotOf θ X.P = X.qm ⟨Real.cos θ, Real.sin θ, 0, 0⟩ := by
  simp only [rotOf, qm, E1]
  push_cast
  simp only [smul_smul, zero_smul, add_zero]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2; ring

theorem rot_Q (θ : ℝ) : rotOf θ X.Q = X.qm ⟨Real.cos θ, 0, Real.sin θ, 0⟩ := by
  simp only [rotOf, qm, E2]
  push_cast
  simp only [smul_smul, zero_smul, add_zero]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2; ring

theorem rot_Y (θ : ℝ) : rotOf θ X.Y = X.qm ⟨Real.cos θ, 0, 0, Real.sin θ⟩ := by
  simp only [rotOf, qm, E3]
  push_cast
  simp only [smul_smul, zero_smul, add_zero]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2; ring

end Pair

/-! ## Observables are bounded in the Loewner order -/

variable {dim : Nat}

theorem psd_smul {A : Square dim} (h : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • A).PosSemidef :=
  h.smul (Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩)

theorem obs_herm {O : Square dim} (h : Obs O) : Oᴴ = O := by
  have := h.1.1
  have e : O = 1 - (1 - O) := by abel
  rw [e, conjTranspose_sub, conjTranspose_one, this.eq]

/-- `O² ≤ 1` for an observable. -/
theorem obs_sq {O : Square dim} (h : Obs O) : (1 - O * O).PosSemidef := by
  have hO := obs_herm h
  have hm : (1 - O)ᴴ = 1 - O := by rw [conjTranspose_sub, conjTranspose_one, hO]
  have hp : (1 + O)ᴴ = 1 + O := by rw [conjTranspose_add, conjTranspose_one, hO]
  have a := h.2.conjTranspose_mul_mul_same (1 - O)
  have b := h.1.conjTranspose_mul_mul_same (1 + O)
  rw [hm] at a
  rw [hp] at b
  have e : 1 - O * O = ((1 / 2 : ℝ) : ℂ) • ((1 - O) * (1 + O) * (1 - O) + (1 + O) * (1 - O) * (1 + O)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, ← Matrix.mul_assoc]
    push_cast
    module
  rw [e]
  exact psd_smul (a.add b) (by norm_num)

/-! ## One rotation for another -/

section Bound

variable {K O' : Square dim}

/-- `K (1 − s·O') K = r·1 − s·K O' K` when `K² = r·1`. -/
theorem kok_psd (hKh : Kᴴ = K) {r : ℝ} (hKK : K * K = (r : ℂ) • 1) (hO' : Obs O') (s : ℝ)
    (hs : s = 1 ∨ s = -1) : ((r : ℂ) • 1 - (s : ℂ) • (K * O' * K)).PosSemidef := by
  have hp : (1 - (s : ℂ) • O').PosSemidef := by
    rcases hs with rfl | rfl
    · simpa using hO'.1
    · have e : (1 : Square dim) - ((-1 : ℝ) : ℂ) • O' = 1 + O' := by
        ext i j; simp
      rw [e]; exact hO'.2
  have := hp.conjTranspose_mul_mul_same K
  rw [hKh] at this
  have e : K * (1 - (s : ℂ) • O') * K = (r : ℂ) • 1 - (s : ℂ) • (K * O' * K) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hKK, Matrix.mul_smul, Matrix.smul_mul]
  rwa [e] at this

/-- The cross term: `(t·r + 1/t)·1 + s·(B + Bᴴ) ≥ 0`, `B = i·K O'`. -/
theorem cross_psd (hKh : Kᴴ = K) {r : ℝ} (hKK : K * K = (r : ℂ) • 1) (hO' : Obs O')
    {t : ℝ} (ht : 0 < t) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (((t * r + 1 / t : ℝ) : ℂ) • 1 +
      (s : ℂ) • (Complex.I • (K * O') - Complex.I • (O' * K))).PosSemidef := by
  have hO'h := obs_herm hO'
  set Z := (t : ℂ) • K + ((s : ℂ) * Complex.I) • O'
  have hZ := Matrix.posSemidef_conjTranspose_mul_self Z
  have hZh : Zᴴ = (t : ℂ) • K - ((s : ℂ) * Complex.I) • O' := by
    simp only [Z, conjTranspose_add, conjTranspose_smul, hKh, hO'h, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg, ← neg_smul, mul_neg]
  rw [hZh] at hZ
  have e : ((t * r + 1 / t : ℝ) : ℂ) • 1 +
      (s : ℂ) • (Complex.I • (K * O') - Complex.I • (O' * K)) =
      ((1 / t : ℝ) : ℂ) • (((t : ℂ) • K - ((s : ℂ) * Complex.I) • O') *
        ((t : ℂ) • K + ((s : ℂ) * Complex.I) • O') + (1 - O' * O')) := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hKK, smul_add, smul_sub]
    have hs2 : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast
    match_scalars <;> field_simp <;> linear_combination (s : ℂ) ^ 2 * Complex.I_sq - hs2
  rw [e]
  exact psd_smul (hZ.add (obs_sq hO')) (by positivity)

/-- The Loewner bounds give the trace bound. -/
theorem trace_le_of_bounds {D ρ : Square dim} {c : ℝ} (hc : 0 < c)
    (h1 : ((c : ℂ) • 1 - D).PosSemidef) (h2 : ((c : ℂ) • 1 + D).PosSemidef)
    (hρ : ρ.PosSemidef) : ‖(D * ρ).trace‖ ≤ c * ρ.trace.re := by
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hobs : Obs (((1 / c : ℝ) : ℂ) • D) := by
    constructor
    · have e : 1 - ((1 / c : ℝ) : ℂ) • D = ((1 / c : ℝ) : ℂ) • ((c : ℂ) • 1 - D) := by
        rw [smul_sub, smul_smul]; push_cast; rw [one_div_mul_cancel hc0]
        simp
      rw [e]; exact psd_smul h1 (by positivity)
    · have e : 1 + ((1 / c : ℝ) : ℂ) • D = ((1 / c : ℝ) : ℂ) • ((c : ℂ) • 1 + D) := by
        rw [smul_add, smul_smul]; push_cast; rw [one_div_mul_cancel hc0]
        simp
      rw [e]; exact psd_smul h2 (by positivity)
  have := obs_trace_le hobs hρ
  rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul] at this
  have hn : ‖((1 / c : ℝ) : ℂ)‖ = 1 / c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn] at this
  have := (div_le_iff₀ hc).mp (by simpa [div_eq_inv_mul] using this)
  linarith

/-- ★★ **The error of replacing one unit quaternion by another**, seen by an observable. -/
theorem conj_bound (X : Pair dim) {u v : Quat} (hu : Quat.normSq u = 1)
    (hv : Quat.normSq v = 1) {O : Square dim} (hO : Obs O) {ρ : Square dim}
    (hρ : ρ.PosSemidef) {η t : ℝ} (hη : 1 - (Quat.dot u v) ^ 2 ≤ η) (ht : 0 < t) :
    ‖(O * (X.qm u * ρ * (X.qm u)ᴴ - X.qm v * ρ * (X.qm v)ᴴ)).trace‖ ≤
      (2 * η + t * η + 1 / t) * ρ.trace.re := by
  set w := Quat.mul (Quat.conj v) u with hw
  have hwn : Quat.normSq w = 1 := by
    rw [hw, Quat.normSq_mul, Quat.normSq_conj, hu, hv, mul_one]
  have hw0 : w.a = Quat.dot u v := Quat.conj_mul_a u v
  have hVW : X.qm v * X.qm w = X.qm u := by
    rw [X.qm_mul, hw, ← Quat.mul_assoc, Quat.mul_conj, hv]
    congr 1; ext <;> simp [Quat.mul]
  set O' := (X.qm v)ᴴ * O * X.qm v with hO'def
  have hO' : Obs O' := obs_conj hO _ (X.qm_unitary hv)
  set K : Square dim := (w.b : ℂ) • X.P + (w.c : ℂ) • X.Q + (w.d : ℂ) • X.Y with hKdef
  have hWK : X.qm w = (w.a : ℂ) • 1 - Complex.I • K := by
    simp only [Pair.qm, Pair.E1, Pair.E2, Pair.E3, K, smul_add, smul_smul]
    module
  have hKh : Kᴴ = K := by
    simp only [K, conjTranspose_add, conjTranspose_smul, X.hP, X.hQ, X.hY, Complex.star_def,
      Complex.conj_ofReal]
  set r2 : ℝ := 1 - w.a ^ 2 with hr2def
  have hr2 : r2 = w.b ^ 2 + w.c ^ 2 + w.d ^ 2 := by
    have := hwn; simp only [Quat.normSq] at this; simp only [r2]; linarith
  have hKK : K * K = (r2 : ℂ) • 1 := by
    simp only [K, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      X.PP, X.QQ, X.YY, X.P_Q, X.Q_P, X.P_Y, X.Y_P, X.Q_Y, X.Y_Q, smul_neg, hr2]
    push_cast
    module
  -- the trace is the dual difference
  have htr : (O * (X.qm u * ρ * (X.qm u)ᴴ - X.qm v * ρ * (X.qm v)ᴴ)).trace =
      (((X.qm w)ᴴ * O' * X.qm w - O') * ρ).trace := by
    rw [Matrix.mul_sub, trace_sub, trace_mul_conj, trace_mul_conj, ← hVW, Matrix.sub_mul,
      trace_sub, conjTranspose_mul]
    simp only [O', Matrix.mul_assoc]
  -- the difference, term by term
  set B := Complex.I • (K * O') - Complex.I • (O' * K) with hBdef
  have hWh : (X.qm w)ᴴ = (w.a : ℂ) • 1 + Complex.I • K := by
    rw [hWK, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hKh,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg,
      ← neg_smul, neg_neg]
  have hD : (X.qm w)ᴴ * O' * X.qm w - O' =
      ((w.a ^ 2 - 1 : ℝ) : ℂ) • O' + (w.a : ℂ) • B + K * O' * K := by
    rw [hWh, hWK]
    simp only [B, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, ← Matrix.mul_assoc]
    push_cast
    match_scalars <;> first | ring1 | linear_combination Complex.I_sq |
      linear_combination (-1 : ℂ) * Complex.I_sq
  set c : ℝ := 2 * η + t * η + 1 / t with hcdef
  have hr2n : 0 ≤ r2 := by rw [hr2]; positivity
  have hr2η : r2 ≤ η := by simp only [r2, hw0]; exact hη
  have hwa : |w.a| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [hr2n]
  have hslack : 0 ≤ c - (2 * r2 + |w.a| * (t * r2 + 1 / t)) := by
    have h1 : |w.a| * (t * r2 + 1 / t) ≤ t * r2 + 1 / t := by
      have : 0 ≤ t * r2 + 1 / t := by positivity
      nlinarith [abs_nonneg w.a]
    have h2 : t * r2 ≤ t * η := mul_le_mul_of_nonneg_left hr2η ht.le
    simp only [c]; linarith
  have hside (s : ℝ) (hs : s = 1 ∨ s = -1) :
      ((c : ℂ) • 1 - (s : ℂ) • ((X.qm w)ᴴ * O' * X.qm w - O')).PosSemidef := by
    have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    have t1 : ((r2 : ℂ) • (1 - ((-s : ℝ) : ℂ) • O')).PosSemidef := by
      have hp : (1 - ((-s : ℝ) : ℂ) • O').PosSemidef := by
        rcases hs' with h | h <;> rw [h]
        · simpa using hO'.1
        · have e : (1 : Square dim) - ((-1 : ℝ) : ℂ) • O' = 1 + O' := by ext i j; simp
          rw [e]; exact hO'.2
      exact psd_smul hp hr2n
    have t3 := kok_psd hKh hKK hO' s hs
    have t4 : (((c - (2 * r2 + |w.a| * (t * r2 + 1 / t)) : ℝ) : ℂ) • (1 : Square dim)).PosSemidef :=
      psd_smul PosSemidef.one hslack
    rcases le_or_gt 0 w.a with ha | ha
    · have t2 := psd_smul (cross_psd hKh hKK hO' ht (-s) hs') (abs_nonneg w.a)
      have e : (c : ℂ) • 1 - (s : ℂ) • ((X.qm w)ᴴ * O' * X.qm w - O') =
          (r2 : ℂ) • (1 - ((-s : ℝ) : ℂ) • O') +
          ((|w.a| : ℝ) : ℂ) • (((t * r2 + 1 / t : ℝ) : ℂ) • 1 + ((-s : ℝ) : ℂ) • B) +
          ((r2 : ℂ) • 1 - (s : ℂ) • (K * O' * K)) +
          ((c - (2 * r2 + |w.a| * (t * r2 + 1 / t)) : ℝ) : ℂ) • (1 : Square dim) := by
        rw [hD, abs_of_nonneg ha]
        simp only [smul_add, smul_sub, smul_smul]
        push_cast
        match_scalars <;> first | ring1 | (rw [hr2def]; push_cast; ring1)
      rw [e]; exact ((t1.add t2).add t3).add t4
    · have t2 := psd_smul (cross_psd hKh hKK hO' ht s hs) (abs_nonneg w.a)
      have e : (c : ℂ) • 1 - (s : ℂ) • ((X.qm w)ᴴ * O' * X.qm w - O') =
          (r2 : ℂ) • (1 - ((-s : ℝ) : ℂ) • O') +
          ((|w.a| : ℝ) : ℂ) • (((t * r2 + 1 / t : ℝ) : ℂ) • 1 + (s : ℂ) • B) +
          ((r2 : ℂ) • 1 - (s : ℂ) • (K * O' * K)) +
          ((c - (2 * r2 + |w.a| * (t * r2 + 1 / t)) : ℝ) : ℂ) • (1 : Square dim) := by
        rw [hD, abs_of_neg ha]
        simp only [smul_add, smul_sub, smul_smul]
        push_cast
        match_scalars <;> first | ring1 | (rw [hr2def]; push_cast; ring1)
      rw [e]; exact ((t1.add t2).add t3).add t4
  have hc : 0 < c := by
    have : 0 ≤ η := le_trans hr2n hr2η
    simp only [c]; positivity
  rw [htr]
  refine trace_le_of_bounds hc (by simpa using hside 1 (Or.inl rfl)) ?_ hρ
  have e : (c : ℂ) • 1 + ((X.qm w)ᴴ * O' * X.qm w - O') =
      (c : ℂ) • 1 - ((-1 : ℝ) : ℂ) • ((X.qm w)ᴴ * O' * X.qm w - O') := by
    ext i j; simp; ring
  rw [e]; exact hside (-1) (Or.inr rfl)

end Bound


#verify_clean Pair.qm_mul
#verify_clean conj_bound

end FormalRV.Descent.Passes.PauliQuat
