import FormalRV.Descent.Passes.Observable.ObsLeaves
import FormalRV.Descent.Passes.SpecTransport
import FormalRV.QParamPPM.MeasureResetCore
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The pass chain's error is a trace norm

The observable capsules bound `|tr (O (X − Y))| ≤ ε` for every `O` with `−1 ≤ O ≤ 1` that acts
trivially on the wires from `D` on (`DClose`).  By Hölder duality this is a trace norm:

    DClose D ε X Y  ⟺  ‖Tr_anc (X − Y)‖₁ ≤ ε          (`dClose_iff_traceNormLe`)

where `anc` is the wires `[D, dim)` (ancillas and records outside the data) and `‖A‖₁ = Σ |λᵢ(A)|`
is the trace norm of a Hermitian matrix.  The partial trace is the existing `forgetRest`, which
returns `Tr_anc(·) ⊗ |0…0⟩⟨0…0|`; tensoring with a pure state does not change the trace norm.

* `trace_obs_le`: `|tr (O A)| ≤ ‖A‖₁` for `−1 ≤ O ≤ 1` (Hölder).
* `signObs`: `U · sign(Λ) · U†` attains it.
* `commutesAt_dualC_resetAt`: the Heisenberg dual of resetting a wire is trivial on that wire.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.Junk (ComFresh)
open FormalRV.QParamSpec.QParamSpec.Meaning (resetAt resetChain forgetRest)
open Matrix
open scoped ComplexOrder

variable {dim : Nat}

/-! ## The trace norm of a Hermitian matrix -/

/-- ★ **The trace norm** `‖A‖₁ = Σ |λᵢ(A)|` of a Hermitian matrix. -/
noncomputable def traceNorm {A : Square dim} (hA : A.IsHermitian) : ℝ :=
  ∑ i, |hA.eigenvalues i|

/-- `‖A‖₁ ≤ ε`, for a Hermitian `A`. -/
def TraceNormLe (A : Square dim) (ε : ℝ) : Prop :=
  ∃ hA : A.IsHermitian, traceNorm hA ≤ ε

theorem traceNorm_nonneg {A : Square dim} (hA : A.IsHermitian) : 0 ≤ traceNorm hA :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The spectral decomposition `A = U Λ U†`. -/
theorem spectral {A : Square dim} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Square dim) *
      diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ)) * (hA.eigenvectorUnitary : Square dim)ᴴ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

theorem unitary_left {A : Square dim} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Square dim)ᴴ * (hA.eigenvectorUnitary : Square dim) = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _

theorem unitary_right {A : Square dim} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Square dim) * (hA.eigenvectorUnitary : Square dim)ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _

/-- The diagonal entries of an observable are real, in `[−1, 1]`. -/
theorem obs_diag {M : Square dim} (h : Obs M) (i : Fin (2 ^ dim)) :
    (M i i).im = 0 ∧ |(M i i).re| ≤ 1 := by
  have h1 := Complex.nonneg_iff.mp (h.1.diag_nonneg (i := i))
  have h2 := Complex.nonneg_iff.mp (h.2.diag_nonneg (i := i))
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Complex.sub_re,
    Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im] at h1 h2
  exact ⟨by linarith [h1.2], abs_le.mpr ⟨by linarith [h2.1], by linarith [h1.1]⟩⟩

theorem trace_mul_diagonal' (N : Square dim) (d : Fin (2 ^ dim) → ℂ) :
    (N * diagonal d).trace = ∑ i, N i i * d i := by
  simp [Matrix.trace, Matrix.mul_diagonal]

/-- ★ **Hölder**: an observable sees at most the trace norm. -/
theorem trace_obs_le {O A : Square dim} (hO : Obs O) (hA : A.IsHermitian) :
    ‖(O * A).trace‖ ≤ traceNorm hA := by
  set U := (hA.eigenvectorUnitary : Square dim)
  set N := Uᴴ * O * U
  have hN : Obs N := obs_conj hO U (unitary_left hA)
  have e : (O * A).trace = (N * diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ))).trace := by
    conv_lhs => rw [spectral hA]
    rw [show O * (U * diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) =
        O * U * diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ by
          simp only [Matrix.mul_assoc],
      trace_mul_comm _ Uᴴ]
    simp only [N, Matrix.mul_assoc]
  rw [e, trace_mul_diagonal']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  obtain ⟨him, hre⟩ := obs_diag hN i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hNi : ‖N i i‖ ≤ 1 := by
    rw [← Complex.re_add_im (N i i), him, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    exact hre
  calc ‖N i i‖ * |hA.eigenvalues i| ≤ 1 * |hA.eigenvalues i| :=
        mul_le_mul_of_nonneg_right hNi (abs_nonneg _)
    _ = |hA.eigenvalues i| := one_mul _

/-- The sign of a Hermitian matrix, `U · sign(Λ) · U†`. -/
noncomputable def signObs {A : Square dim} (hA : A.IsHermitian) : Square dim :=
  (hA.eigenvectorUnitary : Square dim) *
    diagonal (fun i ↦ if hA.eigenvalues i < 0 then (-1 : ℂ) else 1) *
      (hA.eigenvectorUnitary : Square dim)ᴴ

theorem obs_signObs {A : Square dim} (hA : A.IsHermitian) : Obs (signObs hA) := by
  set U := (hA.eigenvectorUnitary : Square dim)
  have hUU := unitary_right hA
  have e1 : ∀ c : ℂ, (1 : Square dim) + c • signObs hA =
      U * diagonal (fun i ↦ 1 + c * (if hA.eigenvalues i < 0 then (-1 : ℂ) else 1)) * Uᴴ := by
    intro c
    have : diagonal (fun i ↦ 1 + c * (if hA.eigenvalues i < 0 then (-1 : ℂ) else 1)) =
        1 + c • diagonal (fun i ↦ if hA.eigenvalues i < 0 then (-1 : ℂ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl
  have psd : ∀ c : ℂ, (c = 1 ∨ c = -1) →
      (U * diagonal (fun i ↦ 1 + c * (if hA.eigenvalues i < 0 then (-1 : ℂ) else 1)) *
        Uᴴ).PosSemidef := by
    intro c hc
    refine (posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same U
    rcases hc with rfl | rfl <;> split_ifs <;> norm_num
  refine ⟨?_, ?_⟩
  · have h := psd (-1) (Or.inr rfl)
    rw [← e1, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := psd 1 (Or.inl rfl)
    rw [← e1, one_smul] at h
    exact h

/-- The sign observable attains the trace norm. -/
theorem trace_signObs {A : Square dim} (hA : A.IsHermitian) :
    (signObs hA * A).trace = ((traceNorm hA : ℝ) : ℂ) := by
  set U := (hA.eigenvectorUnitary : Square dim)
  have hU := unitary_left hA
  rw [congrArg (fun Z ↦ (signObs hA * Z).trace) (spectral hA)]
  unfold signObs
  rw [show U * diagonal (fun i ↦ if hA.eigenvalues i < 0 then (-1 : ℂ) else 1) * Uᴴ *
      (U * diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) =
      U * (diagonal (fun i ↦ if hA.eigenvalues i < 0 then (-1 : ℂ) else 1) * (Uᴴ * U) *
        diagonal (fun i ↦ ((hA.eigenvalues i : ℝ) : ℂ))) * Uᴴ by simp only [Matrix.mul_assoc],
    hU, Matrix.mul_one, diagonal_mul_diagonal, trace_mul_comm, ← Matrix.mul_assoc, hU,
    Matrix.one_mul, trace_diagonal, traceNorm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [abs_of_neg h]; push_cast; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-! ## The partial trace keeps Hermitian matrices Hermitian -/

theorem c_eval_isHermitian : ∀ (C : BaseCom dim) {X : Square dim}, X.IsHermitian →
    (c_eval C X).IsHermitian
  | .cskip, _, h => h
  | .embedU u, _, h => isHermitian_mul_mul_conjTranspose (uc_eval u) h
  | .useq a b, _, h => c_eval_isHermitian b (c_eval_isHermitian a h)
  | .meas _ a b, _, h =>
      (c_eval_isHermitian a (isHermitian_mul_mul_conjTranspose _ h)).add
        (c_eval_isHermitian b (isHermitian_mul_mul_conjTranspose _ h))

/-! ## Resetting a wire, seen from the dual side -/

/-- A two-by-two matrix in the basis `|0⟩⟨0|`, `|0⟩⟨1|`, `|1⟩⟨0|`, `|1⟩⟨1|`. -/
theorem two_by_two (V : Matrix (Fin 2) (Fin 2) ℂ) :
    V = V 0 0 • proj0 + V 0 1 • (proj0 * σx) + V 1 0 • (proj1 * σx) + V 1 1 • proj1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj0, proj1, σx]

theorem σx_proj1 : σx * proj1 = proj0 * σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, σx, Matrix.mul_apply]

theorem σx_proj0 : σx * proj0 = proj1 * σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, proj1, σx, Matrix.mul_apply]

theorem σx_conjTranspose : σxᴴ = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx]

/-- The dual of a reset commutes with the wire's projectors and its flip. -/
theorem reset_dual_comm {R : Type*} [Ring R] {P0 P1 X M : R}
    (h00 : P0 * P0 = P0) (h11 : P1 * P1 = P1) (h01 : P0 * P1 = 0) (h10 : P1 * P0 = 0)
    (hXX : X * X = 1) (hX0 : X * P0 = P1 * X) (hX1 : X * P1 = P0 * X) :
    (P1 * (X * M * X) * P1 + P0 * M * P0) * P0 = P0 * (P1 * (X * M * X) * P1 + P0 * M * P0) ∧
    (P1 * (X * M * X) * P1 + P0 * M * P0) * P1 = P1 * (P1 * (X * M * X) * P1 + P0 * M * P0) ∧
    (P1 * (X * M * X) * P1 + P0 * M * P0) * X = X * (P1 * (X * M * X) * P1 + P0 * M * P0) := by
  have a00 : ∀ y, P0 * (P0 * y) = P0 * y := fun y ↦ by rw [← mul_assoc, h00]
  have a11 : ∀ y, P1 * (P1 * y) = P1 * y := fun y ↦ by rw [← mul_assoc, h11]
  have a01 : ∀ y, P0 * (P1 * y) = 0 := fun y ↦ by rw [← mul_assoc, h01, zero_mul]
  have a10 : ∀ y, P1 * (P0 * y) = 0 := fun y ↦ by rw [← mul_assoc, h10, zero_mul]
  have aXX : ∀ y, X * (X * y) = y := fun y ↦ by rw [← mul_assoc, hXX, one_mul]
  have aX0 : ∀ y, X * (P0 * y) = P1 * (X * y) := fun y ↦ by rw [← mul_assoc, hX0, mul_assoc]
  have aX1 : ∀ y, X * (P1 * y) = P0 * (X * y) := fun y ↦ by rw [← mul_assoc, hX1, mul_assoc]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mul_add, add_mul, mul_assoc, a00, a11, a01, a10, aXX, aX0, aX1, h00, h01,
      hXX, hX0, hX1, mul_zero, add_zero, zero_add, mul_one]
  exact add_comm _ _

/-- ★ **The dual of resetting wire `w` is trivial on `w`**: resetting forgets the wire, so an
observable seen through it cannot depend on the wire. -/
theorem commutesAt_dualC_resetAt {w : Nat} (hw : w < dim) (M : Square dim) :
    CommutesAt (dualC (resetAt dim w) M) w := by
  set P0 := pad_u dim w proj0
  set P1 := pad_u dim w proj1
  set X := pad_u dim w σx
  have e : dualC (resetAt dim w) M = P1 * (X * M * X) * P1 + P0 * M * P0 := by
    show (BaseUCom.proj w dim true)ᴴ * ((uc_eval (BaseUCom.X w : BaseUCom dim))ᴴ * M *
        uc_eval (BaseUCom.X w : BaseUCom dim)) * BaseUCom.proj w dim true +
      (BaseUCom.proj w dim false)ᴴ * M * BaseUCom.proj w dim false = _
    rw [BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose,
      FormalRV.QParamPPM.MeasureResetCore.uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
    rfl
  have h00 : P0 * P0 = P0 := BaseUCom.proj_mul_proj w dim false
  have h11 : P1 * P1 = P1 := BaseUCom.proj_mul_proj w dim true
  have h01 : P0 * P1 = 0 := BaseUCom.proj_mul_proj_ne w dim false true (by decide)
  have h10 : P1 * P0 = 0 := BaseUCom.proj_mul_proj_ne w dim true false (by decide)
  have hXX : X * X = 1 := by rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hw]
  have hX0 : X * P0 = P1 * X := by rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_proj0]
  have hX1 : X * P1 = P0 * X := by rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_proj1]
  obtain ⟨c0, c1, cX⟩ := reset_dual_comm (M := M) h00 h11 h01 h10 hXX hX0 hX1
  intro V
  rw [e]
  set Dm := P1 * (X * M * X) * P1 + P0 * M * P0
  have hV : pad_u dim w V = V 0 0 • P0 + V 0 1 • (P0 * X) + V 1 0 • (P1 * X) + V 1 1 • P1 := by
    conv_lhs => rw [two_by_two V]
    simp only [pad_u_add, pad_u_smul, P0, P1, X, pad_u_mul_pad_u]
  have c0X : Dm * (P0 * X) = P0 * X * Dm := by
    rw [← Matrix.mul_assoc, c0, Matrix.mul_assoc, cX, Matrix.mul_assoc]
  have c1X : Dm * (P1 * X) = P1 * X * Dm := by
    rw [← Matrix.mul_assoc, c1, Matrix.mul_assoc, cX, Matrix.mul_assoc]
  rw [hV]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, c0, c1, c0X, c1X]

/-- Resetting a list of device wires: well formed, and fresh on every wire it does not list. -/
theorem comOK_resetChain : ∀ rs : List Nat, (∀ w ∈ rs, w < dim) → ComOK (resetChain dim rs)
  | [], _ => ComOK.cskip
  | w :: t, h =>
      ComOK.useq (ComOK.meas (h w (by simp)) (ComOK.embedU (UCom.WellTyped.app1 (h w (by simp))))
        ComOK.cskip) (comOK_resetChain t fun v hv ↦ h v (by simp [hv]))

theorem fresh_resetChain (v : Nat) : ∀ rs : List Nat, v ∉ rs → ComFresh v (resetChain dim rs)
  | [], _ => trivial
  | w :: t, h => by
      have hvw : v ≠ w := fun e ↦ h (by simp [e])
      exact ⟨⟨hvw, hvw, trivial⟩, fresh_resetChain v t fun hv ↦ h (by simp [hv])⟩

/-- ★ **The dual of resetting a list of wires is trivial on every one of them.** -/
theorem commutesAt_dualC_resetChain :
    ∀ rs : List Nat, (∀ w ∈ rs, w < dim) → ∀ (M : Square dim), ∀ w ∈ rs,
      CommutesAt (dualC (resetChain dim rs) M) w
  | [], _, _, w, hw => by simp at hw
  | v :: t, h, M, w, hw => by
      show CommutesAt (dualC (resetAt dim v) (dualC (resetChain dim t) M)) w
      by_cases hwv : w = v
      · subst hwv; exact commutesAt_dualC_resetAt (h w (by simp)) _
      · have hwt : w ∈ t := by simpa [hwv] using hw
        exact commutesAt_dualC (h w (by simp [hw])) (resetAt dim v) ⟨hwv, hwv, trivial⟩
          (commutesAt_dualC_resetChain t (fun u hu ↦ h u (by simp [hu])) M w hwt)

/-! ## The error metric is the trace norm of the data marginal -/

/-- The wires outside the data: ancillas and records, from `D` to `dim`. -/
def ancWires (D dim : Nat) : List Nat := (List.range dim).filter (fun w ↦ D ≤ w)

theorem mem_ancWires {D w : Nat} : w ∈ ancWires D dim ↔ D ≤ w ∧ w < dim := by
  simp [ancWires, and_comm]

/-- ★★★ **`DClose` is the trace norm of the data marginal.**  For Hermitian `X − Y`:
`sup {|tr (O (X − Y))| : −1 ≤ O ≤ 1, O trivial on anc} ≤ ε  ⟺  ‖Tr_anc (X − Y)‖₁ ≤ ε`. -/
theorem dClose_iff_traceNormLe {D : Nat} {X Y : Square dim} (hH : (X - Y).IsHermitian) (ε : ℝ) :
    DClose D ε X Y ↔ TraceNormLe (forgetRest dim (ancWires D dim) (X - Y)) ε := by
  have hdev : ∀ w ∈ ancWires D dim, w < dim := fun w hw ↦ (mem_ancWires.mp hw).2
  have hok := comOK_resetChain (dim := dim) (ancWires D dim) hdev
  constructor
  · intro h
    have hA : (forgetRest dim (ancWires D dim) (X - Y)).IsHermitian := c_eval_isHermitian _ hH
    refine ⟨hA, ?_⟩
    have hO : DObs D (dualC (resetChain dim (ancWires D dim)) (signObs hA)) := by
      refine ⟨obs_dualC hok (obs_signObs hA), fun w hw ↦ ?_⟩
      by_cases hwd : w < dim
      · exact commutesAt_dualC_resetChain _ hdev _ w (mem_ancWires.mpr ⟨hw, hwd⟩)
      · intro V
        rw [pad_u_ill_typed V (Nat.not_lt.mp hwd), Matrix.mul_zero, Matrix.zero_mul]
    have := h _ hO
    rw [← trace_dualC] at this
    change ‖(signObs hA * forgetRest dim (ancWires D dim) (X - Y)).trace‖ ≤ ε at this
    rwa [trace_signObs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (traceNorm_nonneg hA)] at this
  · rintro ⟨hA, hle⟩ O hO
    have hinv := invis_c_eval hok (fun v hv ↦ fresh_resetChain v _
      (fun hm ↦ by have := (mem_ancWires.mp hm).1; omega)) O hO.2 (X - Y)
    show ‖(O * (X - Y)).trace‖ ≤ ε
    rw [← hinv]
    exact (trace_obs_le hO.1 hA).trans hle

#verify_clean trace_obs_le
#verify_clean trace_signObs
#verify_clean commutesAt_dualC_resetAt
#verify_clean dClose_iff_traceNormLe

end FormalRV.Descent.Passes
