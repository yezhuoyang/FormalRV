/-
  FormalRV.QParamSpec.Corpus.PhaseBandBasis — ★★★★★★ **A DIAGONAL `Rz` LAYER OVER A WIRE FAMILY.**

      for 0 ≤ i < m:  Rz(wire i, kᵢ)

  ★ `Rz` is DIAGONAL: it multiplies each computational basis state by a phase and moves no
  amplitude between them (`GateLang.lean` records this as `| .Rz _ _, f => f` on the bit action).
  So a layer of them scales `f_to_vec dim f` by ONE number — the product over the wires the
  assignment sets — and that is the whole content of this file.

  ⚠⚠ **THIS IS A DIFFERENT ARM FROM `specTriple_of_phase_eigen`.**  That one is for a GLOBAL
  phase, where every basis state picks up the same factor.  Here the factor DEPENDS ON THE BASIS
  STATE, so the row cannot be an eigenvalue statement — it has to go term by term through the Σ.
  `70_Gidney2025.prog`'s `gGradientPrep` is the first row in the three paper lanes that needs it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParam.Ex1_HBandWires

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.CorpusPhaseBand

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.Framework.BaseCom (c_eval c_eval_embedU)

/-! ## §1 THE LAYER, AND ITS MATRIX -/

/-- the `Com` an `Rz` loop lowers to.  ⚠ `| 0 => Com.cskip`, matching a zero-trip loop. -/
noncomputable def rzCom (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 => Com.useq (rzCom dim wire θ k) (Com.embedU (BaseUCom.Rz (θ k) (wire k)))

noncomputable def rzMat (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) : Nat → Square dim
  | 0     => 1
  | k + 1 => uc_eval (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim) * rzMat dim wire θ k

theorem rzMat_zero (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) : rzMat dim wire θ 0 = 1 := rfl

theorem rzMat_succ (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) (k : Nat) :
    rzMat dim wire θ (k + 1)
      = uc_eval (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim) * rzMat dim wire θ k := rfl

theorem c_eval_rzCom (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) :
    ∀ (m : Nat) (ρ : DensityMat dim),
      c_eval (rzCom dim wire θ m) ρ
        = rzMat dim wire θ m * ρ * (rzMat dim wire θ m).conjTranspose := by
  intro m
  induction m with
  | zero =>
      intro ρ
      show ρ = (1 : Square dim) * ρ * (1 : Square dim).conjTranspose
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
      intro ρ
      show c_eval (Com.embedU (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim))
              (c_eval (rzCom dim wire θ k) ρ) = _
      rw [c_eval_embedU, ih]
      show _ = uc_eval (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim) * rzMat dim wire θ k * ρ *
        (uc_eval (BaseUCom.Rz (θ k) (wire k) : BaseUCom dim) * rzMat dim wire θ k).conjTranspose
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-! ## §2 THE SCALAR IT MULTIPLIES BY

★ ONE number per basis state, and it is a product over the wires the assignment SETS. -/

/-- the phase a layer of `m` trips gives the assignment `f`. -/
noncomputable def rzPhase (wire : Nat → Nat) (θ : Nat → ℝ) (m : Nat) (f : BasisFn) : ℂ :=
  ∏ i ∈ Finset.range m, (if f (wire i) then Complex.exp ((θ i : ℂ) * Complex.I) else 1)

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE LAYER IS A SCALAR ON EVERY BASIS STATE.**  ⚠ Nothing here needs the wires to be
DISTINCT: `Rz` moves no amplitude, so even a repeated wire just multiplies its phase twice — which
is what the product says. -/
theorem rzMat_on_basis (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) :
    ∀ (m : Nat), (∀ i, i < m → wire i < dim) → ∀ (f : BasisFn),
      rzMat dim wire θ m * f_to_vec dim f = rzPhase wire θ m f • f_to_vec dim f := by
  intro m
  induction m with
  | zero =>
      intro _ f
      rw [rzMat_zero, Matrix.one_mul, rzPhase]
      simp
  | succ k ih =>
      intro hfit f
      rw [rzMat_succ, Matrix.mul_assoc, ih (fun i hi => hfit i (by omega)) f,
        Matrix.mul_smul, f_to_vec_Rz_uc_eval dim (wire k) (hfit k (by omega)) (θ k) f,
        smul_smul, rzPhase, rzPhase, Finset.prod_range_succ, mul_comm]

/-- ★ on a band assignment, the phase is the product over the SET bits. -/
theorem rzPhase_bandAssignW (wire : Nat → Nat) (θ : Nat → ℝ) (m x : Nat)
    (hinj : ∀ a b, a < m → b < m → wire a = wire b → a = b) :
    rzPhase wire θ m (FormalRV.QParam.Ex1W.bandAssignW wire m x)
      = ∏ i ∈ Finset.range m,
          (if Nat.testBit x i then Complex.exp ((θ i : ℂ) * Complex.I) else 1) := by
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [FormalRV.QParam.Ex1W.bandAssignW_at wire x m i hi hinj]

/-! ## §3 THE PHASE GRADIENT

★★★★★★ **THE ONE COMPUTATION THE ROW IS ABOUT.**  With `θ i = -(π / 2^(g-i-1))` on wire `i`, the
layer's phase on `|k⟩` is `exp(-2πi·k / 2^g)` — which is `ω(-k, 2^g)`, the `ensures`'s own word.

⚠ THE ANGLE'S EXPONENT COUNTS DOWN (`g - i - 1`), so wire `i` carries weight `2^i`: the identity
`2^(g-i-1) · 2^(i+1) = 2^g` is what turns the per-wire angle into `2π·2^i / 2^g`, and it needs
`i < g` — at `i ≥ g` the `Nat` subtraction saturates and the weight is wrong. -/

/-- ★ a bounded index IS the sum of its set bits' weights. -/
theorem sum_bits_eq (g : Nat) : ∀ k : Nat,
    ∑ i ∈ Finset.range g, (if Nat.testBit k i then 2 ^ i else 0) = k % 2 ^ g := by
  intro k
  induction g with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [Finset.sum_range_succ, ih, mod_two_pow_succ k m]

/-- the per-wire angle of the gradient layer. -/
noncomputable def gradAngle (g : Nat) (i : Nat) : ℝ := -(Real.pi / (2 : ℝ) ^ (g - i - 1))

/-- ★ the angle, rewritten with the wire's WEIGHT visible. -/
theorem gradAngle_eq (g i : Nat) (hi : i < g) :
    gradAngle g i = -(2 * Real.pi * (2 : ℝ) ^ i / (2 : ℝ) ^ g) := by
  have hexp : (2 : ℝ) ^ (g - i - 1) * (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ g := by
    rw [← pow_add]; congr 1; omega
  have hne : ((2 : ℝ) ^ (g - i - 1)) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ g) ≠ 0 := by positivity
  rw [gradAngle]
  congr 1
  rw [div_eq_div_iff hne hne2, ← hexp]
  ring

/-- ★ the set-bit weights, summed in ℂ. -/
theorem sum_bits_cast (g k : Nat) (hk : k < 2 ^ g) :
    (∑ i ∈ Finset.range g, (if Nat.testBit k i then ((2 : ℂ)) ^ i else 0)) = (k : ℂ) := by
  have hN : (∑ i ∈ Finset.range g, (if Nat.testBit k i then 2 ^ i else 0 : ℕ)) = k := by
    rw [sum_bits_eq g k, Nat.mod_eq_of_lt hk]
  have hcast : ((∑ i ∈ Finset.range g, (if Nat.testBit k i then 2 ^ i else 0 : ℕ) : ℕ) : ℂ)
      = ∑ i ∈ Finset.range g, (if Nat.testBit k i then ((2 : ℂ)) ^ i else 0) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hb : Nat.testBit k i <;> simp [hb]
  rw [← hcast, hN]

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE GRADIENT LAYER'S PHASE ON `|k⟩` IS `ω(-k, 2^g)`.** -/
theorem gradPhase_eq (g k : Nat) (hk : k < 2 ^ g) :
    (∏ i ∈ Finset.range g,
        (if Nat.testBit k i then Complex.exp (((gradAngle g i : ℝ) : ℂ) * Complex.I) else 1))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ)) / ((2 : ℂ) ^ g)) := by
  have h2 : ((2 : ℂ) ^ g) ≠ 0 := pow_ne_zero g (by norm_num)
  -- ★ every factor is an `exp`; a CLEAR bit contributes the angle ZERO, not the factor 1
  have hfac : ∀ i ∈ Finset.range g,
      (if Nat.testBit k i then Complex.exp (((gradAngle g i : ℝ) : ℂ) * Complex.I) else 1)
        = Complex.exp ((((if Nat.testBit k i then gradAngle g i else 0) : ℝ) : ℂ)
            * Complex.I) := by
    intro i _
    by_cases hb : Nat.testBit k i
    · rw [if_pos hb, if_pos hb]
    · rw [if_neg hb, if_neg hb]
      norm_num
  -- ★ and each angle is the wire's WEIGHT times one common factor
  have hstep : ∀ i ∈ Finset.range g,
      (((if Nat.testBit k i then gradAngle g i else 0) : ℝ) : ℂ)
        = -(2 * (Real.pi : ℂ) / ((2 : ℂ) ^ g))
            * (if Nat.testBit k i then ((2 : ℂ)) ^ i else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hb : Nat.testBit k i
    · rw [if_pos hb, if_pos hb, gradAngle_eq g i hi]
      push_cast
      field_simp
    · rw [if_neg hb, if_neg hb]
      norm_num
  have hangle : (∑ i ∈ Finset.range g,
        (((if Nat.testBit k i then gradAngle g i else 0) : ℝ) : ℂ))
      = -(2 * (Real.pi : ℂ) * (k : ℂ) / ((2 : ℂ) ^ g)) := by
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, sum_bits_cast g k hk]
    field_simp
  rw [Finset.prod_congr rfl hfac, ← Complex.exp_sum, ← Finset.sum_mul, hangle]
  congr 1
  field_simp

/-! ## §4 THE LOWERING BRIDGE -/

theorem rzCom_eq_foldl (dim : Nat) (wire : Nat → Nat) (θ : Nat → ℝ) :
    ∀ m, rzCom dim wire θ m
      = (List.range m).foldl
          (fun acc k => Com.useq acc (Com.embedU (BaseUCom.Rz (θ k) (wire k)))) Com.cskip := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl

/-- ★★★★★ **AN ASCENDING `Circ` LOOP OF `Rz`s LOWERS TO `rzCom`** — the cell's own lowering is the
only thing that names the family or the angles. -/
theorem toBaseCom_unrollAsc_Rz {dim : Nat} (venv : List (String × Nat))
    (wire : Nat → Nat) (θ : Nat → ℝ) (cell : Nat → Circ)
    (hcell : ∀ k, (cell k).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.Rz (θ k) (wire k)))) :
    ∀ n, (FormalRV.QParam.unrollAsc cell n).toBaseCom [] dim venv 0
        = some (rzCom dim wire θ n) := by
  intro n
  rw [toBaseCom_unrollAsc [] dim venv 0 cell _ hcell n, rzCom_eq_foldl]


end FormalRV.QParamSpec.CorpusPhaseBand
