/-
  FormalRV.QParamPPM.QuarterRotEncapsulation
  ──────────────────────────────────────────
  **★★★★★★ THE `quarterRot` LEAF — the compiled Z-axis quarter rotation IS the gate `S`, up to
  junk, at DENSITY level and at EVERY `dim`.**

  This is the leaf `LoweringComposition` §9 was built for.  `DJ.qppm`'s `quarterRotZSym`
  compiles (`PPMSyntaxPins.quarterRotZSym_alloc`, `rfl`; lowered to `BaseCom` by
  `QuarterRotPin.quarterRotZ_lowers`) to ONE reset, ONE `|Y+⟩` preparation, TWO measurements and
  TWO record-conditioned frame corrections — `2^2 = 4` outcome branches.  ★ THIS FILE IS STATED
  AT ABSTRACT WIRES `Q A M rr r0 r1 : Nat` and imports no paper artifact.  ★ THE FOUR BRANCHES ARE COLLAPSED HERE, ONCE, on the OPERATOR
  `W_A = pad_u A (S·H·P₀)` (not per input state), by `QuarterRotGeneral.branch_*`; past this
  file the gadget is `Com.embedU (Rz (π/2) Q)` and the program proof is the `.prog` proof.

  ## What is proved
  `quarterRotZ_encapsulates`:
      EncapsulatesGateOn [M, rr, r0, r1] (quarterRotZComC dim Q A M rr r0 r1)
                         (BaseUCom.Rz (π/2) Q) (qrJunk dim A rr r0 r1)
  with `qrJunk := mixOn dim r0 ∘ c_eval (useq (mzIntoComC A rr) (useq (prepYComC A)
  (measXrecComC A r1)))` — a channel on the ANCILLA and RECORD wires only, independent of `Q`
  and of the measurement ancilla `M`.  Wires: `Q` data, `A = anc[0]` the rotation ancilla,
  `M = measAnc` the parity ancilla, `rr, r0, r1 = m[base], m[base+1], m[base+2]` the records.

  ## ⚠⚠ WHY THE RELATION IS CONDITIONAL (`CleanLowering.lean`)
  The unconditional `EncapsulatesGate` is FALSE: a dirty `r0` inverts the `Z_Q` correction
  (`quarterRotZ_not_encapsulates_unconditionally`, §8).  The precondition — `M, rr, r0, r1` in
  `|0⟩` — is exactly what the `.qppm` `assumes` pins, so it costs the obligation nothing.

  ## The `|Y+⟩` INVARIANT, not a vector
  The prepared ancilla enters only through ONE operator relation,
      `X_A · W_A = i · Z_A · W_A`          (`padX_prepW`)
  — the statement `Y_A = +1` on the range of `W_A`.  Nothing here fixes `dim = 2`, the data
  register, or a basis; that is what lifts `QuarterRotGeneral`'s four branches off `Fin 4`.

  ## Discipline
  `c_eval` is never unfolded past the constructor lemmas (`c_eval_useq`, `c_eval_skip`) and the
  five leaf rewrites of `MeasureResetCore` §5a; every gate matrix enters through a stated 2×2
  fact (§1).  ⚠ Never `show`/`rfl` through `uc_eval` — its `rotation` is transcendental.

  Verify: `lake build FormalRV.QParamPPM.QuarterRotEncapsulation`.
-/
import FormalRV.QParamPPM.MeasureResetCore
import FormalRV.QParamPPM.LadderConjugation
import FormalRV.QParamPPM.QuarterRotGeneral
import FormalRV.QParamSpecPPM.Semantics.CleanLowering

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamPPM.QuarterRotEncapsulation

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamSpecPPM.Junk
open Matrix

/-! ## §1 THE 2×2 FACTS — every gate matrix, stated once

⚠ `Core` states `rotation_Z` at `+π` and `rotation_S` at `+π/2`; the lowering carries `−π/2^k`
(`GateLangLower.lean`, the `.Rz` arm), so the two literal angles are re-proved here at the sign the
compiler emits. -/

/-- `Rz q (.lit 0)` lowers to `rotation 0 0 (−π/2⁰) = σz`. -/
theorem rotation_lit0 : rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) = σz := by
  unfold rotation σz
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]

/-- `S† = !![1, 0; 0, −i]` — what `Rz q (.lit 1)` lowers to. -/
noncomputable def sdgMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

theorem rotation_lit1 : rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (1 : ℕ))) = sdgMatrix := by
  unfold rotation sdgMatrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]

/-- `sGate q = Z ; S†` in `ToCirc` — and `S† · Z = S`. -/
theorem sdgMatrix_mul_σz : sdgMatrix * σz = sMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sdgMatrix, σz, sMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- **THE PREPARED-ANCILLA OPERATOR** `S·H·P₀` — what the prep does on a `|0⟩` ancilla. -/
noncomputable def prepY : Matrix (Fin 2) (Fin 2) ℂ := sMatrix * hMatrix * proj0

/-- ★★★ **THE `|Y+⟩` INVARIANT**: `X · (S H P₀) = i · Z · (S H P₀)`.  Both sides are
`(1/√2)·!![i, 0; 1, 0]`; no `√2` is ever squared. -/
theorem σx_mul_prepY : σx * prepY = Complex.I • (σz * prepY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prepY, sMatrix, hMatrix, proj0, σx, σz, Matrix.mul_apply, Fin.sum_univ_two,
          ← mul_assoc, Complex.I_mul_I]

/-- `H Z H = X`. -/
theorem hMatrix_σz_hMatrix : hMatrix * σz * hMatrix = σx := by
  have h : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix, σz, σx, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    rw [h] <;> norm_num

theorem σz_mul_proj0 : σz * proj0 = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, proj0, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_mul_σz : proj0 * σz = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, proj0, Matrix.mul_apply, Fin.sum_univ_two]

theorem hMatrix_conjTranspose : hMatrixᴴ = hMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hMatrix, Matrix.conjTranspose_apply]

theorem σz_conjTranspose : (σz : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, Matrix.conjTranspose_apply]

theorem proj0_conjTranspose : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]

theorem sMatrix_conjTranspose : sMatrixᴴ = sdgMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sMatrix, sdgMatrix, Matrix.conjTranspose_apply]

/-- ★ `1 − i·Z = (1 − i)·S` — the rotated-frame operator of `QuarterRotGeneral` §3 IS the gate
`S`, up to the unit scalar `(1−i)/√2`. -/
theorem one_sub_I_σz : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • σz
    = (1 - Complex.I) • sMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, sMatrix] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The source gate: `Rz (π/2)` is `S` exactly (`Core.rotation_S`). -/
theorem uc_eval_Rz_half_pi (dim q : Nat) :
    uc_eval (BaseUCom.Rz (Real.pi / 2) q : BaseUCom dim) = pad_u dim q sMatrix := by
  show pad_u dim q (rotation 0 0 (Real.pi / 2)) = _
  rw [rotation_S]

theorem uc_eval_Rz_lit0 (dim q : Nat) :
    uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) q : BaseUCom dim)
      = pad_u dim q σz := by
  show pad_u dim q (rotation 0 0 _) = _
  rw [rotation_lit0]

theorem uc_eval_Rz_lit1 (dim q : Nat) :
    uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : ℕ))) q : BaseUCom dim)
      = pad_u dim q sdgMatrix := by
  show pad_u dim q (rotation 0 0 _) = _
  rw [rotation_lit1]

theorem uc_eval_H_eq (dim q : Nat) :
    uc_eval (BaseUCom.H q : BaseUCom dim) = pad_u dim q hMatrix := by
  show pad_u dim q (rotation (Real.pi / 2) 0 Real.pi) = _
  rw [rotation_H]

/-! ## §2 PADDED HELPERS -/

theorem padZ_conjTranspose (dim w : Nat) : (pad_u dim w σz)ᴴ = pad_u dim w σz := by
  rw [pad_u_conjTranspose, σz_conjTranspose]

theorem padH_conjTranspose (dim w : Nat) : (pad_u dim w hMatrix)ᴴ = pad_u dim w hMatrix := by
  rw [pad_u_conjTranspose, hMatrix_conjTranspose]

theorem proj_false_eq_pad (dim w : Nat) : BaseUCom.proj w dim false = pad_u dim w proj0 := rfl
theorem proj_true_eq_pad (dim w : Nat) : BaseUCom.proj w dim true = pad_u dim w proj1 := rfl

/-- `Z_w · P⁰_w = P⁰_w` and `P⁰_w · Z_w = P⁰_w`. -/
theorem padZ_mul_proj0 (dim w : Nat) :
    pad_u dim w σz * BaseUCom.proj w dim false = BaseUCom.proj w dim false := by
  show pad_u dim w σz * pad_u dim w proj0 = pad_u dim w proj0
  rw [pad_u_mul_pad_u, σz_mul_proj0]

theorem proj0_mul_padZ (dim w : Nat) :
    BaseUCom.proj w dim false * pad_u dim w σz = BaseUCom.proj w dim false := by
  show pad_u dim w proj0 * pad_u dim w σz = pad_u dim w proj0
  rw [pad_u_mul_pad_u, proj0_mul_σz]

/-- Any padded one-wire operator commutes with a CNOT on two other wires. -/
theorem cnot_comm_pad (dim q a c : Nat) (hcq : c ≠ q) (hca : c ≠ a)
    (N : Matrix (Fin 2) (Fin 2) ℂ) :
    ueval_cnot dim q a * pad_u dim c N = pad_u dim c N * ueval_cnot dim q a :=
  (pad_u_pad_ctrl_disjoint_comm dim c q a N σx hcq hca).symm

/-- A padded operator commutes with a projector on another wire. -/
theorem pad_comm_proj (dim w c : Nat) (hwc : w ≠ c) (N : Matrix (Fin 2) (Fin 2) ℂ) (b : Bool) :
    pad_u dim w N * BaseUCom.proj c dim b = BaseUCom.proj c dim b * pad_u dim w N :=
  pad_u_disjoint_comm' dim w c _ _ hwc

/-- `pad_u` of the 2×2 `S`-form: `(1/2)(1 + s·σ)` padded is `(1/2)(1 + s·pad σ)`. -/
theorem pad_half (dim w : Nat) (hw : w < dim) (s : ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim w ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + s • N))
      = (1 / 2 : ℂ) • ((1 : Square dim) + s • pad_u dim w N) := by
  rw [pad_u_smul, pad_u_add, pad_u_smul, pad_u_one hw]

/-! ## §3 THE COMPILED COMMAND, AS `BaseCom`

Each piece is written exactly as `Circ.toBaseCom` produces it from `PPMSyntaxPins`'s pinned
`Circ` (skips and all — see `quarterRotZ_lowers`), so the pin is `rfl` after unfolding. -/

/-- `Circ.mzInto A rr` lowered: measure `A` into `rr`, then `X_A` if `rr`. -/
noncomputable def mzIntoComC (dim A rr : Nat) : BaseCom dim :=
  Com.useq (Com.meas A (Com.embedU (BaseUCom.X rr)) Com.cskip)
           (Com.meas rr (Com.embedU (BaseUCom.X A)) Com.cskip)

/-- `H ; sGate` on `A` — `sGate = Z ; S†` in `ToCirc`, two `Rz` literals. -/
noncomputable def prepYComC (dim A : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) A))
              (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : ℕ))) A)))

/-- `measP2CircAt` lowered: the `Z_Q Z_A` parity ladder onto `M`, recorded in `r0`. -/
noncomputable def measP2ComC (dim Q A M r0 : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip)
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q M)))
                (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X r0)) Com.cskip)
        (Com.useq
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
                    (Com.embedU (BaseUCom.CNOT Q M)))
          (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip))))

/-- `measP1CircAt` lowered: `X_A` measured through `M`, recorded in `r1`. -/
noncomputable def measP1ComC (dim A M r1 : Nat) : BaseCom dim :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H A)))
    (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X r1)) Com.cskip)
        (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
                  (Com.useq Com.cskip (Com.embedU (BaseUCom.H A))))))

/-- `cif r (frameZ Q)` lowered: `Z_Q` when record `r` reads 1. -/
noncomputable def corrZComC (dim Q r : Nat) : BaseCom dim :=
  Com.meas r (Com.useq Com.cskip
    (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) Q))) Com.cskip

/-- **THE WHOLE GADGET.** -/
noncomputable def quarterRotZComC (dim Q A M rr r0 r1 : Nat) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measP2ComC dim Q A M r0)
      (Com.useq (measP1ComC dim A M r1)
        (Com.useq (corrZComC dim Q r0) (corrZComC dim Q r1))))

/-! ⚠ THE PIN `quarterRotZ_lowers` — `PPMSyntaxPins.quarterRotZCirc` lowers to `quarterRotZComC` at
the evaluated wires — lives in `FormalRV.QParamPPM.QuarterRotPin`, so that THIS file (the
semantics, at abstract wires) does not depend on any one paper's artifact. -/


/-! ## §4 OPERATOR CALCULUS — `conjBy`, `halfProj`, support transport

Every stage below is stated as a sum of `conjBy K ρ` terms.  ★ THE WHOLE BRANCH COLLAPSE IS THEN
EQUALITIES BETWEEN THE `K`s — operators, never the three-part `K * ρ * Kᴴ` — which is what makes
the four branches ONE rewrite each. -/

theorem conjBy_mul {dim : Nat} (P Q : Square dim) (σ : DensityMat dim) :
    conjBy (P * Q) σ = conjBy P (conjBy Q σ) := by
  simp only [conjBy, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conjBy_smul {dim : Nat} (c : ℂ) (P : Square dim) (σ : DensityMat dim) :
    conjBy (c • P) σ = (c * star c) • conjBy P σ := by
  simp only [conjBy, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]

theorem conjBy_add {dim : Nat} (P : Square dim) (σ τ : DensityMat dim) :
    conjBy P (σ + τ) = conjBy P σ + conjBy P τ :=
  conjBy_additive P σ τ

theorem conjBy_smul_arg {dim : Nat} (P : Square dim) (c : ℂ) (σ : DensityMat dim) :
    conjBy P (c • σ) = c • conjBy P σ := by
  simp only [conjBy, Matrix.mul_smul, Matrix.smul_mul]

theorem conjBy_congr {dim : Nat} {P P' : Square dim} (h : P = P') (σ : DensityMat dim) :
    conjBy P σ = conjBy P' σ := by rw [h]

/-- A Hermitian sandwich IS a `conjBy`. -/
theorem herm_sandwich {dim : Nat} (P : Square dim) (hP : Pᴴ = P) (σ : DensityMat dim) :
    P * σ * P = conjBy P σ := by
  simp only [conjBy, hP]

/-- `SuppAt` as a `conjBy` equation. -/
theorem suppAt_conjBy_eq {dim k : Nat} {b : Bool} {σ : DensityMat dim}
    (h : SuppAt dim k b σ) : conjBy (BaseUCom.proj k dim b) σ = σ := by
  show _ * σ * _ᴴ = σ
  rw [BaseUCom.proj_conjTranspose]
  exact h

/-- ★ Support transport by a two-sided sandwich — no Hermiticity needed. -/
theorem suppAt_sandwich {dim k : Nat} {b : Bool} {σ : DensityMat dim} (U V : Square dim)
    (hU : U * BaseUCom.proj k dim b = BaseUCom.proj k dim b * U)
    (hV : BaseUCom.proj k dim b * V = V * BaseUCom.proj k dim b)
    (h : SuppAt dim k b σ) : SuppAt dim k b (U * σ * V) := by
  show BaseUCom.proj k dim b * (U * σ * V) * BaseUCom.proj k dim b = _
  calc BaseUCom.proj k dim b * (U * σ * V) * BaseUCom.proj k dim b
      = (BaseUCom.proj k dim b * U) * σ * (V * BaseUCom.proj k dim b) := by
        simp only [Matrix.mul_assoc]
    _ = (U * BaseUCom.proj k dim b) * σ * (BaseUCom.proj k dim b * V) := by rw [hU, hV]
    _ = U * (BaseUCom.proj k dim b * σ * BaseUCom.proj k dim b) * V := by
        simp only [Matrix.mul_assoc]
    _ = U * σ * V := by rw [h]

theorem suppAt_conjBy {dim k : Nat} {b : Bool} {σ : DensityMat dim} (U : Square dim)
    (hU : U * BaseUCom.proj k dim b = BaseUCom.proj k dim b * U)
    (h : SuppAt dim k b σ) : SuppAt dim k b (conjBy U σ) :=
  suppAt_conj U hU h

/-! ### §4a  Leaf rewrites in `conjBy` form -/

theorem c_eval_embedU_conj {dim : Nat} (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU U) ρ = conjBy (uc_eval U) ρ := rfl

theorem c_eval_cnot_conj {dim : Nat} (q a : Nat) (σ : DensityMat dim) :
    c_eval (Com.embedU (BaseUCom.CNOT q a) : BaseCom dim) σ = conjBy (ueval_cnot dim q a) σ := by
  rw [c_eval_embedU_conj, uc_eval_CNOT_eq]

theorem c_eval_meas_embedU_conj {dim : Nat} (n : Nat) (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.meas n (Com.embedU U) Com.cskip) ρ
      = conjBy (uc_eval U) (conjBy (BaseUCom.proj n dim true) ρ)
        + conjBy (BaseUCom.proj n dim false) ρ := by
  rw [c_eval_meas_embedU]
  simp only [conjBy, BaseUCom.proj_conjTranspose]

theorem c_eval_meas_X_conj {dim : Nat} (n k : Nat) (ρ : DensityMat dim) :
    c_eval (Com.meas n (Com.embedU (BaseUCom.X k)) Com.cskip : BaseCom dim) ρ
      = conjBy (pad_u dim k σx) (conjBy (BaseUCom.proj n dim true) ρ)
        + conjBy (BaseUCom.proj n dim false) ρ := by
  rw [c_eval_meas_embedU_conj, uc_eval_X_eq]

/-! ### §4b  `halfProj` — every projector in sight is `(1 + s·N)/2` -/

/-- `(1 + s·N)/2`. -/
noncomputable def halfProj (dim : Nat) (s : ℂ) (N : Square dim) : Square dim :=
  (1 / 2 : ℂ) • ((1 : Square dim) + s • N)

theorem pauliProjZZZ_eq_halfProj (dim Q A M : Nat) (b : Bool) :
    pauliProjZZZ dim Q A M b
      = halfProj dim (signOf b) (pad_u dim A σz * (pad_u dim Q σz * pad_u dim M σz)) := rfl

theorem proj_eq_halfProj (dim w : Nat) (hw : w < dim) (b : Bool) :
    BaseUCom.proj w dim b = halfProj dim (signOf b) (pad_u dim w σz) :=
  proj_eq_half dim w hw b

theorem signOf_star (b : Bool) : star (signOf b) = signOf b := by
  cases b <;> simp [signOf]

theorem halfProj_conjTranspose {dim : Nat} {s : ℂ} (hs : star s = s) {N : Square dim}
    (hN : Nᴴ = N) : (halfProj dim s N)ᴴ = halfProj dim s N := by
  simp only [halfProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
             Matrix.conjTranspose_one, hN, hs]
  congr 1
  simp

/-- Replacing `N` by `N'` under `halfProj`, on the right of a factor they agree against. -/
theorem halfProj_mul_of_eq {dim : Nat} (s : ℂ) {N N' P : Square dim} (h : N * P = N' * P) :
    halfProj dim s N * P = halfProj dim s N' * P := by
  simp only [halfProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, h]

theorem mul_halfProj_of_eq {dim : Nat} (s : ℂ) {N N' P : Square dim} (h : P * N = P * N') :
    P * halfProj dim s N = P * halfProj dim s N' := by
  simp only [halfProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, h]

/-- ★ A sandwich by `Π3` on a `P`-supported state is the sandwich by `Π` when the two agree
against `P` on both sides. -/
theorem conjBy_reduce {dim : Nat} (Pi3 Pi P : Square dim) (σ : DensityMat dim)
    (hσ : P * σ * P = σ) (h1 : Pi3 * P = Pi * P) (h2 : P * Pi3 = P * Pi) :
    Pi3 * σ * Pi3 = Pi * σ * Pi := by
  rw [← hσ]
  calc Pi3 * (P * σ * P) * Pi3 = (Pi3 * P) * σ * (P * Pi3) := by simp only [Matrix.mul_assoc]
    _ = (Pi * P) * σ * (P * Pi) := by rw [h1, h2]
    _ = Pi * (P * σ * P) * Pi := by simp only [Matrix.mul_assoc]

/-! ## §5 THE STAGES -/

/-! ### §5a  `mzInto` — the reset lands the rotation ancilla in `|0⟩` -/

/-- ★ `mzInto A rr` on an `rr`-clean state leaves `A` clean — `mz_lands_in_zero`'s shape, for the
compiler's `measure ; cif` pair rather than the source `mz` gadget. -/
theorem mzInto_lands_clean (dim A rr : Nat) (hA : A < dim) (hrr : rr < dim) (hArr : A ≠ rr)
    (ρ : DensityMat dim) (hρ : SuppAt dim rr false ρ) :
    SuppAt dim A false (c_eval (mzIntoComC dim A rr) ρ) := by
  unfold mzIntoComC
  simp only [c_eval_useq]
  rw [c_eval_meas_X dim A rr]
  have h1rr : SuppAt dim rr true
      (pad_u dim rr σx * (BaseUCom.proj A dim true * ρ * BaseUCom.proj A dim true)
        * pad_u dim rr σx) :=
    suppAt_flip_ft hrr (suppAt_proj_other hArr true hρ)
  have h1A : SuppAt dim A true
      (pad_u dim rr σx * (BaseUCom.proj A dim true * ρ * BaseUCom.proj A dim true)
        * pad_u dim rr σx) :=
    suppAt_X_other (Ne.symm hArr) (suppAt_of_proj dim A true ρ)
  have h0rr : SuppAt dim rr false (BaseUCom.proj A dim false * ρ * BaseUCom.proj A dim false) :=
    suppAt_proj_other hArr false hρ
  have h0A : SuppAt dim A false (BaseUCom.proj A dim false * ρ * BaseUCom.proj A dim false) :=
    suppAt_of_proj dim A false ρ
  apply suppAt_meas
  · rw [c_eval_embedU_eq, uc_eval_X_eq, pad_u_conjTranspose, σx_conjTranspose]
    apply suppAt_flip_tf hA
    rw [Matrix.mul_add, Matrix.add_mul, suppAt_kill_ft h0rr, add_zero]
    exact suppAt_proj_other (Ne.symm hArr) true h1A
  · rw [c_eval_skip, Matrix.mul_add, Matrix.add_mul, suppAt_kill_tf h1rr, zero_add]
    exact suppAt_proj_other (Ne.symm hArr) false h0A

/-! ### §5b  The `|Y+⟩` preparation on a clean ancilla is ONE operator `W_A = pad_u A (S·H·P₀)` -/

theorem prepY_channel (dim A : Nat) (ρ₁ : DensityMat dim) (hρ₁ : SuppAt dim A false ρ₁) :
    c_eval (prepYComC dim A) ρ₁ = conjBy (pad_u dim A prepY) ρ₁ := by
  unfold prepYComC
  simp only [c_eval_useq]
  rw [c_eval_embedU_conj, c_eval_embedU_conj, c_eval_embedU_conj, uc_eval_H_eq, uc_eval_Rz_lit0,
      uc_eval_Rz_lit1, ← conjBy_mul, ← conjBy_mul, pad_u_mul_pad_u, pad_u_mul_pad_u,
      sdgMatrix_mul_σz]
  have hclean : conjBy (BaseUCom.proj A dim false) ρ₁ = ρ₁ := suppAt_conjBy_eq hρ₁
  rw [proj_false_eq_pad] at hclean
  conv_lhs => rw [← hclean]
  rw [← conjBy_mul, pad_u_mul_pad_u]
  rfl

/-! ### §5c  `measP2` — the joint `Z_Q Z_A Z_M` measurement, recorded in `r0` -/

/-- ★★★ `measP2` IS the projective measurement of `Z_A Z_Q Z_M` with the outcome copied into `r0`
by `X_{r0}` — unconditionally, at every input.  (`ladder2_conj_proj` does the ladder.) -/
theorem measP2_channel (dim Q A M r0 : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (hr0Q : r0 ≠ Q) (hr0A : r0 ≠ A) (hr0M : r0 ≠ M)
    (ρ : DensityMat dim) :
    c_eval (measP2ComC dim Q A M r0) ρ
      = conjBy (pad_u dim r0 σx) (conjBy (pauliProjZZZ dim Q A M true) ρ)
        + conjBy (pauliProjZZZ dim Q A M false) ρ := by
  unfold measP2ComC
  simp only [c_eval_useq, c_eval_skip, c_eval_cnot_conj, c_eval_meas_X_conj, conjBy_add,
             ← conjBy_mul]
  have hXQ : ∀ t : Square dim, ueval_cnot dim Q M * (pad_u dim r0 σx * t)
      = pad_u dim r0 σx * (ueval_cnot dim Q M * t) := fun t => by
    rw [← Matrix.mul_assoc, cnot_comm_pad dim Q M r0 hr0Q hr0M, Matrix.mul_assoc]
  have hXA : ∀ t : Square dim, ueval_cnot dim A M * (pad_u dim r0 σx * t)
      = pad_u dim r0 σx * (ueval_cnot dim A M * t) := fun t => by
    rw [← Matrix.mul_assoc, cnot_comm_pad dim A M r0 hr0A hr0M, Matrix.mul_assoc]
  have hlad : ∀ b : Bool,
      ueval_cnot dim Q M * (ueval_cnot dim A M * (BaseUCom.proj M dim b
        * (ueval_cnot dim A M * ueval_cnot dim Q M))) = pauliProjZZZ dim Q A M b := by
    intro b
    have h := ladder2_conj_proj dim Q A M hQ hA hM hQA hQM hAM b
    simpa only [Matrix.mul_assoc] using h
  simp only [hXQ, hXA, hlad, conjBy_mul]

/-! ### §5d  On an `M`-clean state the `Z_A Z_Q Z_M` projector IS the `Z_A Z_Q` projector -/

/-- `Π^{ZZ}_b := (1 + s_b · Z_A Z_Q)/2`. -/
noncomputable def projZZ (dim Q A : Nat) (b : Bool) : Square dim :=
  halfProj dim (signOf b) (pad_u dim A σz * pad_u dim Q σz)

/-- ★ Hermitian-`P` reduction in `conjBy` form: only ONE side (`h1`) is needed — the other is its
adjoint. -/
theorem conjBy_reduce_herm {dim : Nat} (Pi3 Pi P : Square dim) (σ : DensityMat dim)
    (hP : Pᴴ = P) (hσ : conjBy P σ = σ) (h1 : Pi3 * P = Pi * P) :
    conjBy Pi3 σ = conjBy Pi σ := by
  have h2 : P * Pi3ᴴ = P * Piᴴ := by
    have := congrArg Matrix.conjTranspose h1
    simpa only [Matrix.conjTranspose_mul, hP] using this
  rw [← hσ]
  simp only [conjBy, hP]
  calc Pi3 * (P * σ * P) * Pi3ᴴ = (Pi3 * P) * σ * (P * Pi3ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (Pi * P) * σ * (P * Piᴴ) := by rw [h1, h2]
    _ = Pi * (P * σ * P) * Piᴴ := by simp only [Matrix.mul_assoc]

theorem pauliProjZZZ_mul_proj0 (dim Q A M : Nat) (b : Bool) :
    pauliProjZZZ dim Q A M b * BaseUCom.proj M dim false
      = projZZ dim Q A b * BaseUCom.proj M dim false := by
  rw [pauliProjZZZ_eq_halfProj, projZZ]
  apply halfProj_mul_of_eq
  simp only [Matrix.mul_assoc, padZ_mul_proj0]

/-- ★ On an `M`-clean state the `M` factor of the joint projector is invisible. -/
theorem conjBy_pauliProjZZZ_clean {dim Q A M : Nat} (b : Bool) {τ : DensityMat dim}
    (hτ : SuppAt dim M false τ) :
    conjBy (pauliProjZZZ dim Q A M b) τ = conjBy (projZZ dim Q A b) τ :=
  conjBy_reduce_herm _ _ _ τ (BaseUCom.proj_conjTranspose M dim false) (suppAt_conjBy_eq hτ)
    (pauliProjZZZ_mul_proj0 dim Q A M b)

/-- ★ `measP2` on an `M`-clean input measures `Z_A Z_Q` into `r0`. -/
theorem measP2_channel_clean (dim Q A M r0 : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) (hr0Q : r0 ≠ Q) (hr0A : r0 ≠ A) (hr0M : r0 ≠ M)
    (τ : DensityMat dim) (hτ : SuppAt dim M false τ) :
    c_eval (measP2ComC dim Q A M r0) τ
      = conjBy (pad_u dim r0 σx) (conjBy (projZZ dim Q A true) τ)
        + conjBy (projZZ dim Q A false) τ := by
  rw [measP2_channel dim Q A M r0 hQ hA hM hQA hQM hAM hr0Q hr0A hr0M τ,
      conjBy_pauliProjZZZ_clean true hτ, conjBy_pauliProjZZZ_clean false hτ]

/-! ### §5e  `measP1` — the `X_A` measurement, recorded in `r1` -/

/-- `U · halfProj(N) · U = halfProj(U N U)` for an involution `U`. -/
theorem halfProj_conj {dim : Nat} (U : Square dim) (hU : U * U = 1) (s : ℂ) (N : Square dim) :
    U * (halfProj dim s N * U) = halfProj dim s (U * (N * U)) := by
  simp only [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
             Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, hU]

/-- `Λ_b := L_{AM} · P^M_b · L_{AM} = (1 + s_b Z_A Z_M)/2` — the one-rung ladder conjugation. -/
theorem ladder1_conj_proj (dim A M : Nat) (hA : A < dim) (hM : M < dim) (hAM : A ≠ M)
    (b : Bool) :
    ueval_cnot dim A M * (BaseUCom.proj M dim b * ueval_cnot dim A M)
      = halfProj dim (signOf b) (pad_u dim A σz * pad_u dim M σz) := by
  rw [proj_eq_halfProj dim M hM b, halfProj_conj _ (cnot_involutive dim A M hA hM hAM)]
  congr 1
  rw [← Matrix.mul_assoc]
  exact cnot_conj_padZ dim A M hA hM hAM

/-- `measP1`, unconditionally: `H_A Λ_b H_A`, recorded into `r1`. -/
theorem measP1_channel (dim A M r1 : Nat) (hA : A < dim) (hM : M < dim) (hAM : A ≠ M)
    (hr1A : r1 ≠ A) (hr1M : r1 ≠ M) (ρ : DensityMat dim) :
    c_eval (measP1ComC dim A M r1) ρ
      = conjBy (pad_u dim r1 σx)
          (conjBy (pad_u dim A hMatrix
            * (halfProj dim (signOf true) (pad_u dim A σz * pad_u dim M σz)
                * pad_u dim A hMatrix)) ρ)
        + conjBy (pad_u dim A hMatrix
            * (halfProj dim (signOf false) (pad_u dim A σz * pad_u dim M σz)
                * pad_u dim A hMatrix)) ρ := by
  unfold measP1ComC
  simp only [c_eval_useq, c_eval_skip, c_eval_embedU_conj, c_eval_meas_X_conj, uc_eval_H_eq,
             uc_eval_CNOT_eq, conjBy_add, ← conjBy_mul]
  have hXL : ∀ t : Square dim, ueval_cnot dim A M * (pad_u dim r1 σx * t)
      = pad_u dim r1 σx * (ueval_cnot dim A M * t) := fun t => by
    rw [← Matrix.mul_assoc, cnot_comm_pad dim A M r1 hr1A hr1M, Matrix.mul_assoc]
  have hXH : ∀ t : Square dim, pad_u dim A hMatrix * (pad_u dim r1 σx * t)
      = pad_u dim r1 σx * (pad_u dim A hMatrix * t) := fun t => by
    rw [← Matrix.mul_assoc, pad_u_disjoint_comm' dim A r1 _ _ (Ne.symm hr1A), Matrix.mul_assoc]
  have hlad : ∀ b : Bool,
      ueval_cnot dim A M * (BaseUCom.proj M dim b * (ueval_cnot dim A M * pad_u dim A hMatrix))
        = halfProj dim (signOf b) (pad_u dim A σz * pad_u dim M σz) * pad_u dim A hMatrix := by
    intro b
    rw [← ladder1_conj_proj dim A M hA hM hAM b]
    simp only [Matrix.mul_assoc]
  simp only [hXL, hXH, hlad, conjBy_mul]

/-- `P^X_b := (1 + s_b · X_A)/2`. -/
noncomputable def projX (dim A : Nat) (b : Bool) : Square dim :=
  halfProj dim (signOf b) (pad_u dim A σx)

theorem padH_mul_padH (dim A : Nat) (hA : A < dim) :
    pad_u dim A hMatrix * pad_u dim A hMatrix = 1 := by
  rw [pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id hA]

theorem padH_padZ_padH (dim A : Nat) :
    pad_u dim A hMatrix * (pad_u dim A σz * pad_u dim A hMatrix) = pad_u dim A σx := by
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u, ← Matrix.mul_assoc, hMatrix_σz_hMatrix]

/-- ★ On an `M`-clean state, `H_A Λ_b H_A` acts as the `X_A` projector. -/
theorem conjBy_measX_clean {dim A M : Nat} (hA : A < dim) (hAM : A ≠ M) (b : Bool)
    {τ : DensityMat dim} (hτ : SuppAt dim M false τ) :
    conjBy (pad_u dim A hMatrix
        * (halfProj dim (signOf b) (pad_u dim A σz * pad_u dim M σz) * pad_u dim A hMatrix)) τ
      = conjBy (projX dim A b) τ := by
  rw [conjBy_mul, conjBy_mul]
  have hτ' : SuppAt dim M false (conjBy (pad_u dim A hMatrix) τ) :=
    suppAt_conjBy _ (pad_comm_proj dim A M hAM hMatrix false) hτ
  have h1 : halfProj dim (signOf b) (pad_u dim A σz * pad_u dim M σz) * BaseUCom.proj M dim false
      = halfProj dim (signOf b) (pad_u dim A σz) * BaseUCom.proj M dim false :=
    halfProj_mul_of_eq _ (by rw [Matrix.mul_assoc, padZ_mul_proj0])
  rw [conjBy_reduce_herm _ _ _ _ (BaseUCom.proj_conjTranspose M dim false)
        (suppAt_conjBy_eq hτ') h1]
  rw [← conjBy_mul, ← conjBy_mul]
  simp only [Matrix.mul_assoc]
  rw [halfProj_conj _ (padH_mul_padH dim A hA), padH_padZ_padH]
  rfl

/-- ★ `measP1` on an `M`-clean state IS the `X_A` measurement, recorded into `r1`. -/
theorem measP1_channel_clean (dim A M r1 : Nat) (hA : A < dim) (hM : M < dim) (hAM : A ≠ M)
    (hr1A : r1 ≠ A) (hr1M : r1 ≠ M) (τ : DensityMat dim) (hτ : SuppAt dim M false τ) :
    c_eval (measP1ComC dim A M r1) τ
      = conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) τ)
        + conjBy (projX dim A false) τ := by
  rw [measP1_channel dim A M r1 hA hM hAM hr1A hr1M τ, conjBy_measX_clean hA hAM true hτ,
      conjBy_measX_clean hA hAM false hτ]

/-! ### §5f  The two `Z_Q` corrections -/

theorem corrZ_channel (dim Q r : Nat) (σ : DensityMat dim) :
    c_eval (corrZComC dim Q r) σ
      = conjBy (pad_u dim Q σz) (conjBy (BaseUCom.proj r dim true) σ)
        + conjBy (BaseUCom.proj r dim false) σ := by
  rw [corrZComC, c_eval_meas_skipseq, c_eval_meas_embedU_conj, uc_eval_Rz_lit0]

/-! ## §6 BOOKKEEPING — supports of the four branches, commutations, the junk command -/

theorem conjBy_one {dim : Nat} (σ : DensityMat dim) : conjBy (1 : Square dim) σ = σ := by
  simp [conjBy]

theorem conjBy_zero {dim : Nat} (P : Square dim) : conjBy P (0 : DensityMat dim) = 0 := by
  simp [conjBy]

theorem conjBy_comm_of {dim : Nat} {P Q : Square dim} (h : P * Q = Q * P) (σ : DensityMat dim) :
    conjBy P (conjBy Q σ) = conjBy Q (conjBy P σ) := by
  rw [← conjBy_mul, ← conjBy_mul, h]

theorem suppAt_conjBy_kill_ft {dim k : Nat} {σ : DensityMat dim} (h : SuppAt dim k false σ) :
    conjBy (BaseUCom.proj k dim true) σ = 0 := by
  show _ * σ * _ᴴ = 0
  rw [BaseUCom.proj_conjTranspose]
  exact suppAt_kill_ft h

theorem suppAt_conjBy_kill_tf {dim k : Nat} {σ : DensityMat dim} (h : SuppAt dim k true σ) :
    conjBy (BaseUCom.proj k dim false) σ = 0 := by
  show _ * σ * _ᴴ = 0
  rw [BaseUCom.proj_conjTranspose]
  exact suppAt_kill_tf h

theorem suppAt_conjBy_flip_ft {dim k : Nat} (hk : k < dim) {σ : DensityMat dim}
    (h : SuppAt dim k false σ) : SuppAt dim k true (conjBy (pad_u dim k σx) σ) := by
  show SuppAt dim k true (_ * σ * _ᴴ)
  rw [padX_conjTranspose]
  exact suppAt_flip_ft hk h

theorem halfProj_comm {dim : Nat} (s : ℂ) {N P : Square dim} (h : N * P = P * N) :
    halfProj dim s N * P = P * halfProj dim s N := by
  simp only [halfProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
             Matrix.one_mul, Matrix.mul_one, h]

theorem projZZ_comm_pad {dim Q A c : Nat} (hAc : A ≠ c) (hQc : Q ≠ c) (b : Bool)
    (N : Matrix (Fin 2) (Fin 2) ℂ) :
    projZZ dim Q A b * pad_u dim c N = pad_u dim c N * projZZ dim Q A b := by
  apply halfProj_comm
  rw [Matrix.mul_assoc, pad_u_disjoint_comm' dim Q c _ _ hQc, ← Matrix.mul_assoc,
      pad_u_disjoint_comm' dim A c _ _ hAc, Matrix.mul_assoc]

theorem projZZ_comm_proj {dim Q A c : Nat} (hAc : A ≠ c) (hQc : Q ≠ c) (b b' : Bool) :
    projZZ dim Q A b * BaseUCom.proj c dim b' = BaseUCom.proj c dim b' * projZZ dim Q A b :=
  projZZ_comm_pad hAc hQc b _

theorem projX_comm_pad {dim A c : Nat} (hAc : A ≠ c) (b : Bool) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    projX dim A b * pad_u dim c N = pad_u dim c N * projX dim A b :=
  halfProj_comm _ (pad_u_disjoint_comm' dim A c _ _ hAc)

theorem projX_comm_proj {dim A c : Nat} (hAc : A ≠ c) (b b' : Bool) :
    projX dim A b * BaseUCom.proj c dim b' = BaseUCom.proj c dim b' * projX dim A b :=
  projX_comm_pad hAc b _

theorem padZ_mul_padZ (dim Q : Nat) (hQ : Q < dim) : pad_u dim Q σz * pad_u dim Q σz = 1 := by
  rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hQ]

theorem conjBy_padZ_padZ (dim Q : Nat) (hQ : Q < dim) (σ : DensityMat dim) :
    conjBy (pad_u dim Q σz) (conjBy (pad_u dim Q σz) σ) = σ := by
  rw [← conjBy_mul, padZ_mul_padZ dim Q hQ, conjBy_one]

/-- ★ A record-conditioned `Z` on a state whose `r`-support is split between two summands fires on
exactly the tagged one. -/
theorem corr_on_split {dim : Nat} (Z P1 P0 : Square dim) (σt σf : DensityMat dim)
    (ht1 : conjBy P1 σt = σt) (ht0 : conjBy P0 σt = 0)
    (hf1 : conjBy P1 σf = 0) (hf0 : conjBy P0 σf = σf) :
    conjBy Z (conjBy P1 (σt + σf)) + conjBy P0 (σt + σf) = conjBy Z σt + σf := by
  simp only [conjBy_add, ht1, ht0, hf1, hf0, conjBy_zero, add_zero, zero_add]

/-! ### §6a  The record-only `X_A` measurement — the junk's own command -/

/-- `H_A ; measure A → r1 ; H_A` — what `measP1` IS once `M` is known clean. -/
noncomputable def measXrecComC (dim A r1 : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.meas A (Com.embedU (BaseUCom.X r1)) Com.cskip) (Com.embedU (BaseUCom.H A)))

theorem padH_proj_padH (dim A : Nat) (hA : A < dim) (b : Bool) :
    pad_u dim A hMatrix * (BaseUCom.proj A dim b * pad_u dim A hMatrix) = projX dim A b := by
  rw [proj_eq_halfProj dim A hA b, halfProj_conj _ (padH_mul_padH dim A hA), padH_padZ_padH]
  rfl

theorem measXrec_channel (dim A r1 : Nat) (hA : A < dim) (hr1A : r1 ≠ A) (τ : DensityMat dim) :
    c_eval (measXrecComC dim A r1) τ
      = conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) τ)
        + conjBy (projX dim A false) τ := by
  unfold measXrecComC
  simp only [c_eval_useq, c_eval_embedU_conj, c_eval_meas_X_conj, uc_eval_H_eq, conjBy_add,
             ← conjBy_mul]
  have hXH : ∀ t : Square dim, pad_u dim A hMatrix * (pad_u dim r1 σx * t)
      = pad_u dim r1 σx * (pad_u dim A hMatrix * t) := fun t => by
    rw [← Matrix.mul_assoc, pad_u_disjoint_comm' dim A r1 _ _ (Ne.symm hr1A), Matrix.mul_assoc]
  simp only [hXH, padH_proj_padH dim A hA, conjBy_mul]

/-- **THE JUNK COMMAND**: reset `A` (into `rr`), prepare `|Y+⟩` on `A`, measure `X_A` into `r1`. -/
noncomputable def qrJunkCom (dim A rr r1 : Nat) : BaseCom dim :=
  Com.useq (mzIntoComC dim A rr) (Com.useq (prepYComC dim A) (measXrecComC dim A r1))

/-- **THE JUNK**: the junk command, then `r0` fully decohered. -/
noncomputable def qrJunk (dim A rr r0 r1 : Nat) : DensityMat dim → DensityMat dim :=
  mixOn dim r0 ∘ c_eval (qrJunkCom dim A rr r1)

theorem mixOn_conjBy (dim A : Nat) (σ : DensityMat dim) :
    mixOn dim A σ = (1 / 2 : ℂ) • (σ + conjBy (pad_u dim A σx) σ) := by
  simp only [mixOn, conjBy, padX_conjTranspose]

/-! ### §6b  Freshness — every wire the junk does not touch -/

theorem mzInto_fresh {dim A rr w : Nat} (hwA : w ≠ A) (hwrr : w ≠ rr) :
    ComFresh w (mzIntoComC dim A rr) := by
  simp only [mzIntoComC, ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
  exact ⟨⟨hwA, hwrr⟩, ⟨hwrr, hwA⟩⟩

theorem prepY_fresh {dim A w : Nat} (hwA : w ≠ A) : ComFresh w (prepYComC dim A) := by
  simp only [prepYComC, ComFresh, BaseUCom.H, BaseUCom.Rz, BaseUCom.is_fresh]
  exact ⟨hwA, hwA, hwA⟩

theorem measXrec_fresh {dim A r1 w : Nat} (hwA : w ≠ A) (hwr1 : w ≠ r1) :
    ComFresh w (measXrecComC dim A r1) := by
  simp only [measXrecComC, ComFresh, BaseUCom.H, BaseUCom.X, BaseUCom.is_fresh, and_true]
  exact ⟨hwA, ⟨hwA, hwr1⟩, hwA⟩

theorem qrJunkCom_fresh {dim A rr r1 w : Nat} (hwA : w ≠ A) (hwrr : w ≠ rr) (hwr1 : w ≠ r1) :
    ComFresh w (qrJunkCom dim A rr r1) := by
  show ComFresh w (mzIntoComC dim A rr)
    ∧ ComFresh w (prepYComC dim A) ∧ ComFresh w (measXrecComC dim A r1)
  exact ⟨mzInto_fresh hwA hwrr, prepY_fresh hwA, measXrec_fresh hwA hwr1⟩

/-! ## §7 ★★★★★ THE BRANCH COLLAPSE — four operator identities, one scalar each

`branch_00/01/10/11` (QuarterRotGeneral) at `A := Z_A Z_Q`, `B := X_A`, `C := Z_Q`, `v := W_A`.
The `|Y+⟩` invariant `hY` is `X_A W_A = i · Z_A W_A` (`σx_mul_prepY`, padded) — an OPERATOR
identity, so nothing here is about `dim = 2`. -/

theorem signOf_false : signOf false = 1 := rfl
theorem signOf_true : signOf true = -1 := rfl

/-- The `Z_Q` correction fired by parity `e`. -/
noncomputable def corrOp (dim Q : Nat) (e : Bool) : Square dim :=
  if e then pad_u dim Q σz else 1

theorem corrOp_ff (dim Q : Nat) : corrOp dim Q (false != false) = 1 := rfl
theorem corrOp_ft (dim Q : Nat) : corrOp dim Q (false != true) = pad_u dim Q σz := rfl
theorem corrOp_tf (dim Q : Nat) : corrOp dim Q (true != false) = pad_u dim Q σz := rfl
theorem corrOp_tt (dim Q : Nat) : corrOp dim Q (true != true) = 1 := rfl

theorem padS_of_padZ (dim Q : Nat) (hQ : Q < dim) :
    (1 : Square dim) - Complex.I • pad_u dim Q σz = (1 - Complex.I) • pad_u dim Q sMatrix := by
  rw [← pad_u_smul, ← pad_u_one hQ, ← pad_u_sub, one_sub_I_σz, pad_u_smul]

theorem hyp_AA (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) :
    (pad_u dim A σz * pad_u dim Q σz) * (pad_u dim A σz * pad_u dim Q σz) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pad_u dim Q σz), pad_u_disjoint_comm' dim Q A _ _ hQA,
      Matrix.mul_assoc, padZ_mul_padZ dim Q hQ, Matrix.mul_one, padZ_mul_padZ dim A hA]

theorem hyp_AB (dim Q A : Nat) (hQA : Q ≠ A) :
    (pad_u dim A σz * pad_u dim Q σz) * pad_u dim A σx
      = -(pad_u dim A σx * (pad_u dim A σz * pad_u dim Q σz)) := by
  have h1 : pad_u dim A σz * pad_u dim Q σz * pad_u dim A σx
      = pad_u dim A (σz * σx) * pad_u dim Q σz := by
    rw [Matrix.mul_assoc, pad_u_disjoint_comm' dim Q A _ _ hQA, ← Matrix.mul_assoc,
        pad_u_mul_pad_u]
  have h2 : pad_u dim A σx * (pad_u dim A σz * pad_u dim Q σz)
      = pad_u dim A (σx * σz) * pad_u dim Q σz := by
    rw [← Matrix.mul_assoc, pad_u_mul_pad_u]
  rw [h1, h2, σx_mul_σz_eq_neg, pad_u_neg, Matrix.neg_mul]
  exact (neg_neg _).symm

theorem hyp_CA (dim Q A : Nat) (hQA : Q ≠ A) :
    pad_u dim Q σz * (pad_u dim A σz * pad_u dim Q σz)
      = (pad_u dim A σz * pad_u dim Q σz) * pad_u dim Q σz := by
  rw [← Matrix.mul_assoc, pad_u_disjoint_comm' dim Q A _ _ hQA]

theorem hyp_Y (dim Q A : Nat) (hQ : Q < dim) (hQA : Q ≠ A) :
    pad_u dim A σx * pad_u dim A prepY
      = Complex.I • (pad_u dim Q σz * ((pad_u dim A σz * pad_u dim Q σz) * pad_u dim A prepY)) := by
  have h : pad_u dim Q σz * ((pad_u dim A σz * pad_u dim Q σz) * pad_u dim A prepY)
      = pad_u dim A σz * pad_u dim A prepY := by
    rw [← Matrix.mul_assoc, hyp_CA dim Q A hQA]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pad_u dim Q σz), padZ_mul_padZ dim Q hQ, Matrix.one_mul]
  rw [h, pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_prepY, pad_u_smul]

theorem branch_scalar_a : ((1 - Complex.I) / 2) * star ((1 - Complex.I) / 2) = 1 / 2 := by
  rw [Complex.star_def, Complex.mul_conj]
  norm_num [Complex.normSq_apply]

theorem branch_scalar_b :
    (Complex.I * (1 - Complex.I) / 2) * star (Complex.I * (1 - Complex.I) / 2) = 1 / 2 := by
  rw [Complex.star_def, Complex.mul_conj]
  norm_num [Complex.normSq_apply]

/-- ★★★★★ **EACH BRANCH, AFTER ITS CORRECTION, IS `S_Q` UP TO A SCALAR OF MODULUS `1/√2`.** -/
theorem branch_operator (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (b b' : Bool) :
    ∃ c : ℂ, c * star c = 1 / 2 ∧
      corrOp dim Q (b != b') * (projX dim A b' * (projZZ dim Q A b * pad_u dim A prepY))
        = c • (pad_u dim Q sMatrix * (projX dim A b' * pad_u dim A prepY)) := by
  have hAA := hyp_AA dim Q A hQ hA hQA
  have hCC := padZ_mul_padZ dim Q hQ
  have hAB := hyp_AB dim Q A hQA
  have hCA := hyp_CA dim Q A hQA
  have hY := hyp_Y dim Q A hQ hQA
  have hS := padS_of_padZ dim Q hQ
  cases b <;> cases b'
  · refine ⟨(1 - Complex.I) / 2, branch_scalar_a, ?_⟩
    simp only [corrOp_ff, projX, projZZ, halfProj, signOf_false, one_smul, Matrix.one_mul,
               Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [FormalRV.QParamPPM.QuarterRotGeneral.branch_00 hAA hCC hAB hCA hY, hS, Matrix.smul_mul,
        smul_smul]
    congr 1
    ring
  · refine ⟨Complex.I * (1 - Complex.I) / 2, branch_scalar_b, ?_⟩
    simp only [corrOp_ft, projX, projZZ, halfProj, signOf_false, signOf_true, one_smul,
               neg_one_smul, ← sub_eq_add_neg, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
               smul_smul]
    rw [FormalRV.QParamPPM.QuarterRotGeneral.branch_01 hAA hCC hAB hCA hY, smul_smul, hS,
        Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · refine ⟨Complex.I * (1 - Complex.I) / 2, branch_scalar_b, ?_⟩
    simp only [corrOp_tf, projX, projZZ, halfProj, signOf_false, signOf_true, one_smul,
               neg_one_smul, ← sub_eq_add_neg, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
               smul_smul]
    rw [FormalRV.QParamPPM.QuarterRotGeneral.branch_10 hAA hCC hAB hCA hY, smul_smul, hS,
        Matrix.smul_mul, smul_smul]
    congr 1
    ring
  · refine ⟨(1 - Complex.I) / 2, branch_scalar_a, ?_⟩
    simp only [corrOp_tt, projX, projZZ, halfProj, signOf_true, neg_one_smul, ← sub_eq_add_neg,
               Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [FormalRV.QParamPPM.QuarterRotGeneral.branch_11 hAA hCC hAB hCA hY, hS, Matrix.smul_mul,
        smul_smul]
    congr 1
    ring

/-- The branch collapse in `conjBy` form: the scalar's modulus is what survives. -/
theorem branch_conjBy (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A) (b b' : Bool)
    (σ : DensityMat dim) :
    conjBy (corrOp dim Q (b != b'))
        (conjBy (projX dim A b') (conjBy (projZZ dim Q A b) (conjBy (pad_u dim A prepY) σ)))
      = (1 / 2 : ℂ) • conjBy (pad_u dim Q sMatrix)
          (conjBy (projX dim A b') (conjBy (pad_u dim A prepY) σ)) := by
  obtain ⟨c, hc, h⟩ := branch_operator dim Q A hQ hA hQA b b'
  simp only [← conjBy_mul]
  rw [h, conjBy_smul, hc]

/-! ## §8 ★★★★★ THE ASSEMBLY — `quarterRot` on clean ancillas IS `S_Q` up to junk

The four branch instances (`branch_tt/ft/tf/ff`) are the ONLY place the four branches are
mentioned; everything after is bookkeeping about WHICH record wire is set. -/

/-- The output on the `b`-th `X_A` branch: `S_Q · P^X_b · W_A · ρ₁ · (…)†`. -/
noncomputable def qrOut (dim Q A : Nat) (b : Bool) (ρ₁ : DensityMat dim) : DensityMat dim :=
  conjBy (pad_u dim Q sMatrix) (conjBy (projX dim A b) (conjBy (pad_u dim A prepY) ρ₁))

theorem branch_tt (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (σ : DensityMat dim) :
    conjBy (projX dim A true) (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) σ))
      = (1 / 2 : ℂ) • qrOut dim Q A true σ := by
  have h := branch_conjBy dim Q A hQ hA hQA true true σ
  rw [corrOp_tt, conjBy_one] at h
  exact h

theorem branch_ff (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (σ : DensityMat dim) :
    conjBy (projX dim A false) (conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) σ))
      = (1 / 2 : ℂ) • qrOut dim Q A false σ := by
  have h := branch_conjBy dim Q A hQ hA hQA false false σ
  rw [corrOp_ff, conjBy_one] at h
  exact h

theorem branch_ft (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (σ : DensityMat dim) :
    conjBy (pad_u dim Q σz)
        (conjBy (projX dim A true) (conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) σ)))
      = (1 / 2 : ℂ) • qrOut dim Q A true σ := by
  have h := branch_conjBy dim Q A hQ hA hQA false true σ
  rw [corrOp_ft] at h
  exact h

theorem branch_tf (dim Q A : Nat) (hQ : Q < dim) (hA : A < dim) (hQA : Q ≠ A)
    (σ : DensityMat dim) :
    conjBy (pad_u dim Q σz)
        (conjBy (projX dim A false) (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) σ)))
      = (1 / 2 : ℂ) • qrOut dim Q A false σ := by
  have h := branch_conjBy dim Q A hQ hA hQA true false σ
  rw [corrOp_tf] at h
  exact h

/-- ★ The record-conditioned `Z_Q` on a state split by its `r`-record. -/
theorem corrZ_on_split (dim Q r : Nat) (σt σf : DensityMat dim)
    (ht : SuppAt dim r true σt) (hf : SuppAt dim r false σf) :
    c_eval (corrZComC dim Q r) (σt + σf) = conjBy (pad_u dim Q σz) σt + σf := by
  rw [corrZ_channel]
  exact corr_on_split _ _ _ σt σf (suppAt_conjBy_eq ht) (suppAt_conjBy_kill_tf ht)
    (suppAt_conjBy_kill_ft hf) (suppAt_conjBy_eq hf)

/-- ★★★★★ **AFTER THE `|Y+⟩` PREP, ON CLEAN `M r0 r1`, THE REST OF `quarterRot` IS `S_Q`
UP TO THE RECORD WIRES.** The four `T_{r0 r1}` branches collapse to `S_Q P^X_{r1} W_A`; the
scalar `1/2` is the Born weight of `r0`, which the junk decoheres (`mixOn r0`). -/
theorem quarterRot_after_prep (dim Q A M r0 r1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M)
    (hr0Q : r0 ≠ Q) (hr0A : r0 ≠ A) (hr0M : r0 ≠ M)
    (hr1Q : r1 ≠ Q) (hr1A : r1 ≠ A) (hr1M : r1 ≠ M) (hr0r1 : r0 ≠ r1)
    (ρ₁ : DensityMat dim) (hM1 : SuppAt dim M false ρ₁) (h0 : SuppAt dim r0 false ρ₁)
    (h1 : SuppAt dim r1 false ρ₁) :
    c_eval (corrZComC dim Q r1) (c_eval (corrZComC dim Q r0) (c_eval (measP1ComC dim A M r1)
        (c_eval (measP2ComC dim Q A M r0) (conjBy (pad_u dim A prepY) ρ₁))))
      = (1 / 2 : ℂ) •
        (conjBy (pad_u dim r1 σx) (conjBy (pad_u dim r0 σx) (qrOut dim Q A true ρ₁))
          + conjBy (pad_u dim r1 σx) (qrOut dim Q A true ρ₁)
          + conjBy (pad_u dim r0 σx) (qrOut dim Q A false ρ₁)
          + qrOut dim Q A false ρ₁) := by
  -- the prepared state keeps `M r0 r1` clean (`W_A` acts on `A` only)
  have h2M : SuppAt dim M false (conjBy (pad_u dim A prepY) ρ₁) :=
    suppAt_conjBy _ (pad_comm_proj dim A M hAM prepY false) hM1
  have h2r0 : SuppAt dim r0 false (conjBy (pad_u dim A prepY) ρ₁) :=
    suppAt_conjBy _ (pad_comm_proj dim A r0 (Ne.symm hr0A) prepY false) h0
  have h2r1 : SuppAt dim r1 false (conjBy (pad_u dim A prepY) ρ₁) :=
    suppAt_conjBy _ (pad_comm_proj dim A r1 (Ne.symm hr1A) prepY false) h1
  -- `measP2`: the `Z_A Z_Q` measurement into `r0`
  rw [measP2_channel_clean dim Q A M r0 hQ hA hM hQA hQM hAM hr0Q hr0A hr0M _ h2M]
  -- supports of the two `r0` branches
  have hσt_M : SuppAt dim M false
      (conjBy (pad_u dim r0 σx) (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) ρ₁))) :=
    suppAt_conjBy _ (pad_comm_proj dim r0 M hr0M σx false)
      (suppAt_conjBy _ (projZZ_comm_proj hAM hQM true false) h2M)
  have hσt_r0 : SuppAt dim r0 true
      (conjBy (pad_u dim r0 σx) (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) ρ₁))) :=
    suppAt_conjBy_flip_ft hr0
      (suppAt_conjBy _ (projZZ_comm_proj (Ne.symm hr0A) (Ne.symm hr0Q) true false) h2r0)
  have hσt_r1 : SuppAt dim r1 false
      (conjBy (pad_u dim r0 σx) (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) ρ₁))) :=
    suppAt_conjBy _ (pad_comm_proj dim r0 r1 hr0r1 σx false)
      (suppAt_conjBy _ (projZZ_comm_proj (Ne.symm hr1A) (Ne.symm hr1Q) true false) h2r1)
  have hσf_M : SuppAt dim M false
      (conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) ρ₁)) :=
    suppAt_conjBy _ (projZZ_comm_proj hAM hQM false false) h2M
  have hσf_r0 : SuppAt dim r0 false
      (conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) ρ₁)) :=
    suppAt_conjBy _ (projZZ_comm_proj (Ne.symm hr0A) (Ne.symm hr0Q) false false) h2r0
  have hσf_r1 : SuppAt dim r1 false
      (conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) ρ₁)) :=
    suppAt_conjBy _ (projZZ_comm_proj (Ne.symm hr1A) (Ne.symm hr1Q) false false) h2r1
  generalize hσt : conjBy (pad_u dim r0 σx)
      (conjBy (projZZ dim Q A true) (conjBy (pad_u dim A prepY) ρ₁)) = σt
    at hσt_M hσt_r0 hσt_r1 ⊢
  generalize hσf : conjBy (projZZ dim Q A false) (conjBy (pad_u dim A prepY) ρ₁) = σf
    at hσf_M hσf_r0 hσf_r1 ⊢
  -- `measP1`: the `X_A` measurement into `r1`
  rw [measP1_channel_clean dim A M r1 hA hM hAM hr1A hr1M _ (suppAt_add hσt_M hσf_M)]
  -- the four branches `T_{r0 r1}`, regrouped by `r0`
  have hS : conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) (σt + σf))
        + conjBy (projX dim A false) (σt + σf)
      = (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σt) + conjBy (projX dim A false) σt)
        + (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σf)
            + conjBy (projX dim A false) σf) := by
    simp only [conjBy_add]; abel
  have hTtt_r0 : SuppAt dim r0 true (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σt)) :=
    suppAt_conjBy _ (pad_comm_proj dim r1 r0 (Ne.symm hr0r1) σx true)
      (suppAt_conjBy _ (projX_comm_proj (Ne.symm hr0A) true true) hσt_r0)
  have hTtf_r0 : SuppAt dim r0 true (conjBy (projX dim A false) σt) :=
    suppAt_conjBy _ (projX_comm_proj (Ne.symm hr0A) false true) hσt_r0
  have hTft_r0 : SuppAt dim r0 false (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σf)) :=
    suppAt_conjBy _ (pad_comm_proj dim r1 r0 (Ne.symm hr0r1) σx false)
      (suppAt_conjBy _ (projX_comm_proj (Ne.symm hr0A) true false) hσf_r0)
  have hTff_r0 : SuppAt dim r0 false (conjBy (projX dim A false) σf) :=
    suppAt_conjBy _ (projX_comm_proj (Ne.symm hr0A) false false) hσf_r0
  have hTtt_r1 : SuppAt dim r1 true (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σt)) :=
    suppAt_conjBy_flip_ft hr1 (suppAt_conjBy _ (projX_comm_proj (Ne.symm hr1A) true false) hσt_r1)
  have hTtf_r1 : SuppAt dim r1 false (conjBy (projX dim A false) σt) :=
    suppAt_conjBy _ (projX_comm_proj (Ne.symm hr1A) false false) hσt_r1
  have hTft_r1 : SuppAt dim r1 true (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σf)) :=
    suppAt_conjBy_flip_ft hr1 (suppAt_conjBy _ (projX_comm_proj (Ne.symm hr1A) true false) hσf_r1)
  have hTff_r1 : SuppAt dim r1 false (conjBy (projX dim A false) σf) :=
    suppAt_conjBy _ (projX_comm_proj (Ne.symm hr1A) false false) hσf_r1
  -- the `r0` correction
  rw [hS, corrZ_on_split dim Q r0 _ _ (suppAt_add hTtt_r0 hTtf_r0) (suppAt_add hTft_r0 hTff_r0)]
  -- regroup by `r1`
  have hS2 : conjBy (pad_u dim Q σz)
        (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σt) + conjBy (projX dim A false) σt)
        + (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σf)
            + conjBy (projX dim A false) σf)
      = (conjBy (pad_u dim Q σz) (conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σt))
            + conjBy (pad_u dim r1 σx) (conjBy (projX dim A true) σf))
        + (conjBy (pad_u dim Q σz) (conjBy (projX dim A false) σt)
            + conjBy (projX dim A false) σf) := by
    rw [conjBy_add]; abel
  -- the `r1` correction
  rw [hS2, corrZ_on_split dim Q r1 _ _
        (suppAt_add (suppAt_conjBy _ (pad_comm_proj dim Q r1 (Ne.symm hr1Q) σz true) hTtt_r1)
          hTft_r1)
        (suppAt_add (suppAt_conjBy _ (pad_comm_proj dim Q r1 (Ne.symm hr1Q) σz false) hTtf_r1)
          hTff_r1)]
  rw [conjBy_add, conjBy_padZ_padZ dim Q hQ]
  -- restore the branches and collapse each
  subst hσt hσf
  rw [conjBy_comm_of (projX_comm_pad (Ne.symm hr0A) true σx),
      conjBy_comm_of (projX_comm_pad (Ne.symm hr0A) false σx),
      conjBy_comm_of (pad_u_disjoint_comm' dim Q r0 σz σx (Ne.symm hr0Q)),
      conjBy_comm_of (pad_u_disjoint_comm' dim Q r1 σz σx (Ne.symm hr1Q)),
      branch_tt dim Q A hQ hA hQA, branch_ff dim Q A hQ hA hQA, branch_ft dim Q A hQ hA hQA,
      branch_tf dim Q A hQ hA hQA]
  simp only [conjBy_smul_arg, smul_add]
  abel

/-- ★★★★★★ **THE LEAF: `quarterRot` (Z-axis) ENCAPSULATES `S_Q` ON CLEAN ANCILLAS.**

`EncapsulatesGateOn [M, rr, r0, r1] (compiled quarterRot) (Rz (π/2) Q) qrJunk` — the compiled
gadget, on any input whose four ancilla/record wires are `|0⟩`, equals `S_Q` followed by a
junk channel that never touches `Q`. There are no branches left in this statement. -/
theorem quarterRotZ_encapsulates (dim Q A M rr r0 r1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hrr : rr < dim) (hr0 : r0 < dim)
    (hr1 : r1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    (hAM : A ≠ M) (hArr : A ≠ rr) (hAr0 : A ≠ r0) (hAr1 : A ≠ r1)
    (hMrr : M ≠ rr) (hMr0 : M ≠ r0) (hMr1 : M ≠ r1)
    (hrr0 : rr ≠ r0) (hrr1 : rr ≠ r1) (hr0r1 : r0 ≠ r1) :
    EncapsulatesGateOn [M, rr, r0, r1] (quarterRotZComC dim Q A M rr r0 r1)
      (BaseUCom.Rz (Real.pi / 2) Q) (qrJunk dim A rr r0 r1) := by
  intro ρ hρ
  have hρM : SuppAt dim M false ρ := hρ M (by simp)
  have hρrr : SuppAt dim rr false ρ := hρ rr (by simp)
  have hρr0 : SuppAt dim r0 false ρ := hρ r0 (by simp)
  have hρr1 : SuppAt dim r1 false ρ := hρ r1 (by simp)
  -- after the reset: `A` clean, and `M r0 r1` still clean
  have h1A : SuppAt dim A false (c_eval (mzIntoComC dim A rr) ρ) :=
    mzInto_lands_clean dim A rr hA hrr hArr ρ hρrr
  have h1M : SuppAt dim M false (c_eval (mzIntoComC dim A rr) ρ) :=
    suppAt_c_eval_of_fresh hM _ (mzInto_fresh (Ne.symm hAM) hMrr) hρM
  have h1r0 : SuppAt dim r0 false (c_eval (mzIntoComC dim A rr) ρ) :=
    suppAt_c_eval_of_fresh hr0 _ (mzInto_fresh (Ne.symm hAr0) (Ne.symm hrr0)) hρr0
  have h1r1 : SuppAt dim r1 false (c_eval (mzIntoComC dim A rr) ρ) :=
    suppAt_c_eval_of_fresh hr1 _ (mzInto_fresh (Ne.symm hAr1) (Ne.symm hrr1)) hρr1
  -- LHS: the compiled gadget
  unfold quarterRotZComC
  simp only [c_eval_useq]
  rw [prepY_channel dim A _ h1A,
      quarterRot_after_prep dim Q A M r0 r1 hQ hA hM hr0 hr1 hQA hQM hAM (Ne.symm hQr0) (Ne.symm hAr0)
        (Ne.symm hMr0) (Ne.symm hQr1) (Ne.symm hAr1) (Ne.symm hMr1) hr0r1 _ h1M h1r0 h1r1]
  -- RHS: `S_Q`, then the junk — and `S_Q` passes through the junk (it is fresh for `Q`)
  simp only [qrJunk, Function.comp]
  rw [c_eval_embedU_conj, uc_eval_Rz_half_pi]
  have hRL := resourceLocal_c_eval_of_fresh sMatrix hQ (qrJunkCom dim A rr r1)
    (qrJunkCom_fresh hQA hQrr hQr1)
  have hRL' : conjBy (pad_u dim Q sMatrix) (c_eval (qrJunkCom dim A rr r1) ρ)
      = c_eval (qrJunkCom dim A rr r1) (conjBy (pad_u dim Q sMatrix) ρ) := hRL ρ
  rw [← hRL']
  unfold qrJunkCom
  simp only [c_eval_useq]
  rw [prepY_channel dim A _ h1A, measXrec_channel dim A r1 hA (Ne.symm hAr1), mixOn_conjBy]
  simp only [conjBy_add, qrOut]
  rw [conjBy_comm_of (pad_u_disjoint_comm' dim Q r1 sMatrix σx hQr1),
      conjBy_comm_of (pad_u_disjoint_comm' dim r0 r1 σx σx hr0r1)]
  congr 1
  abel


/-! ## §9 ★★★★★ THE `X`-AXIS LEAF — `H_Q`-CONJUGATION TRANSPORT, NOT A SECOND BRANCH COLLAPSE

`quarterRotX` differs from `quarterRotZ` in exactly two places: the parity ladder is wrapped in
`H_Q` (`measP2XCircAt`), and the two corrections are `X_Q` instead of `Z_Q`.  Both are the `H_Q`
conjugates of the `Z` pieces, and every other stage is `Q`-fresh — so the compiled `X` gadget IS
`H_Q ∘ quarterRotZ ∘ H_Q` as a channel (`quarterRotX_eq_conjH`), and its encapsulation is the `Z`
one transported.  ⚠ No branch is re-examined here: the four-way collapse of §7 is used, not
repeated. -/

/-- ⚠ `c_eval_useq`/`c_eval_skip`/`c_eval_embedU_conj` are `rfl` theorems, so `simp` uses them
DEFINITIONALLY and hands the kernel a `c_eval` unfolding of the whole gadget — which times out on
a 12-node body.  These wrappers are NOT `rfl` proofs, so `simp` rewrites with a proof term. -/
theorem c_eval_useq_rw {dim : Nat} (c₁ c₂ : BaseCom dim) (ρ : DensityMat dim) :
    c_eval (Com.useq c₁ c₂) ρ = c_eval c₂ (c_eval c₁ ρ) := (c_eval_useq c₁ c₂ ρ).trans rfl

theorem c_eval_skip_rw {dim : Nat} (ρ : DensityMat dim) :
    c_eval (Com.cskip : BaseCom dim) ρ = ρ := (c_eval_skip ρ).trans rfl

theorem c_eval_embedU_rw {dim : Nat} (U : BaseUCom dim) (ρ : DensityMat dim) :
    c_eval (Com.embedU U) ρ = conjBy (uc_eval U) ρ := (c_eval_embedU_conj U ρ).trans rfl

/-- `measP2XCircAt` lowered: the parity ladder wrapped in `H_Q`. -/
noncomputable def measP2XComC (dim Q A M r0 : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H Q))) Com.cskip)
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q M)))
                (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X r0)) Com.cskip)
        (Com.useq
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
                    (Com.embedU (BaseUCom.CNOT Q M)))
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H Q))) Com.cskip))))

/-- `cif r (frameX Q)` lowered: `X_Q` when record `r` reads 1. -/
noncomputable def corrXComC (dim Q r : Nat) : BaseCom dim :=
  Com.meas r (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip

/-- **THE WHOLE `X` GADGET** — `quarterRotZComC` with the two `X`-flavoured pieces swapped in. -/
noncomputable def quarterRotXComC (dim Q A M rr r0 r1 : Nat) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measP2XComC dim Q A M r0)
      (Com.useq (measP1ComC dim A M r1)
        (Com.useq (corrXComC dim Q r0) (corrXComC dim Q r1))))

theorem conjBy_padH_padH (dim Q : Nat) (hQ : Q < dim) (σ : DensityMat dim) :
    conjBy (pad_u dim Q hMatrix) (conjBy (pad_u dim Q hMatrix) σ) = σ := by
  rw [← conjBy_mul, padH_mul_padH dim Q hQ, conjBy_one]

/-- The `X` ladder is the `Z` ladder in `H_Q` clothing — syntactically, after unfolding. -/
theorem measP2X_transport (dim Q A M r0 : Nat) (τ : DensityMat dim) :
    c_eval (measP2XComC dim Q A M r0) τ
      = conjBy (pad_u dim Q hMatrix)
          (c_eval (measP2ComC dim Q A M r0) (conjBy (pad_u dim Q hMatrix) τ)) := by
  simp only [measP2XComC, measP2ComC, c_eval_useq_rw, c_eval_skip_rw, c_eval_embedU_rw,
             uc_eval_H_eq]

theorem measP2_of_X (dim Q A M r0 : Nat) (hQ : Q < dim) (τ : DensityMat dim) :
    c_eval (measP2ComC dim Q A M r0) (conjBy (pad_u dim Q hMatrix) τ)
      = conjBy (pad_u dim Q hMatrix) (c_eval (measP2XComC dim Q A M r0) τ) := by
  rw [measP2X_transport, conjBy_padH_padH dim Q hQ]

theorem corrX_channel (dim Q r : Nat) (σ : DensityMat dim) :
    c_eval (corrXComC dim Q r) σ
      = conjBy (pad_u dim Q σx) (conjBy (BaseUCom.proj r dim true) σ)
        + conjBy (BaseUCom.proj r dim false) σ := by
  rw [corrXComC, c_eval_meas_skipseq, c_eval_meas_embedU_conj, uc_eval_X_eq]

theorem padH_mul_padX (dim Q : Nat) :
    pad_u dim Q hMatrix * pad_u dim Q σx = pad_u dim Q σz * pad_u dim Q hMatrix := by
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σz_mul_hMatrix]

/-- `Z_Q`-correction after `H_Q` IS `H_Q` after the `X_Q`-correction. -/
theorem corrZ_of_X (dim Q r : Nat) (hQr : Q ≠ r) (σ : DensityMat dim) :
    c_eval (corrZComC dim Q r) (conjBy (pad_u dim Q hMatrix) σ)
      = conjBy (pad_u dim Q hMatrix) (c_eval (corrXComC dim Q r) σ) := by
  rw [corrZ_channel, corrX_channel, conjBy_add,
      ← conjBy_mul (pad_u dim Q hMatrix) (pad_u dim Q σx), padH_mul_padX, conjBy_mul,
      conjBy_comm_of (pad_comm_proj dim Q r hQr hMatrix true),
      conjBy_comm_of (pad_comm_proj dim Q r hQr hMatrix false)]

theorem measP1_fresh {dim A M r1 w : Nat} (hwA : w ≠ A) (hwM : w ≠ M) (hwr1 : w ≠ r1) :
    ComFresh w (measP1ComC dim A M r1) := by
  simp [measP1ComC, ComFresh, BaseUCom.H, BaseUCom.X, BaseUCom.CNOT, BaseUCom.is_fresh,
        hwA, hwM, hwr1]

theorem measP2_fresh {dim Q A M r0 w : Nat} (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M)
    (hwr0 : w ≠ r0) : ComFresh w (measP2ComC dim Q A M r0) := by
  simp [measP2ComC, ComFresh, BaseUCom.X, BaseUCom.CNOT, BaseUCom.is_fresh, hwQ, hwA, hwM, hwr0]

theorem measP2X_fresh {dim Q A M r0 w : Nat} (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M)
    (hwr0 : w ≠ r0) : ComFresh w (measP2XComC dim Q A M r0) := by
  simp [measP2XComC, ComFresh, BaseUCom.H, BaseUCom.X, BaseUCom.CNOT, BaseUCom.is_fresh,
        hwQ, hwA, hwM, hwr0]

theorem corrZ_fresh {dim Q r w : Nat} (hwQ : w ≠ Q) (hwr : w ≠ r) :
    ComFresh w (corrZComC dim Q r) := by
  simp [corrZComC, ComFresh, BaseUCom.Rz, BaseUCom.is_fresh, hwQ, hwr]

theorem corrX_fresh {dim Q r w : Nat} (hwQ : w ≠ Q) (hwr : w ≠ r) :
    ComFresh w (corrXComC dim Q r) := by
  simp [corrXComC, ComFresh, BaseUCom.X, BaseUCom.is_fresh, hwQ, hwr]

/-- A wire the `Z` gadget never names stays untouched by it. -/
theorem quarterRotZ_fresh {dim Q A M rr r0 r1 w : Nat} (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M)
    (hwrr : w ≠ rr) (hwr0 : w ≠ r0) (hwr1 : w ≠ r1) :
    ComFresh w (quarterRotZComC dim Q A M rr r0 r1) := by
  show (ComFresh w (mzIntoComC dim A rr) ∧ ComFresh w (prepYComC dim A))
    ∧ ComFresh w (measP2ComC dim Q A M r0) ∧ ComFresh w (measP1ComC dim A M r1)
    ∧ ComFresh w (corrZComC dim Q r0) ∧ ComFresh w (corrZComC dim Q r1)
  exact ⟨⟨mzInto_fresh hwA hwrr, prepY_fresh hwA⟩,
    measP2_fresh hwQ hwA hwM hwr0, measP1_fresh hwA hwM hwr1,
    corrZ_fresh hwQ hwr0, corrZ_fresh hwQ hwr1⟩

theorem quarterRotX_fresh {dim Q A M rr r0 r1 w : Nat} (hwQ : w ≠ Q) (hwA : w ≠ A) (hwM : w ≠ M)
    (hwrr : w ≠ rr) (hwr0 : w ≠ r0) (hwr1 : w ≠ r1) :
    ComFresh w (quarterRotXComC dim Q A M rr r0 r1) := by
  show (ComFresh w (mzIntoComC dim A rr) ∧ ComFresh w (prepYComC dim A))
    ∧ ComFresh w (measP2XComC dim Q A M r0) ∧ ComFresh w (measP1ComC dim A M r1)
    ∧ ComFresh w (corrXComC dim Q r0) ∧ ComFresh w (corrXComC dim Q r1)
  exact ⟨⟨mzInto_fresh hwA hwrr, prepY_fresh hwA⟩,
    measP2X_fresh hwQ hwA hwM hwr0, measP1_fresh hwA hwM hwr1,
    corrX_fresh hwQ hwr0, corrX_fresh hwQ hwr1⟩

/-- ★★★★ **THE `X` GADGET IS THE `Z` GADGET CONJUGATED BY `H_Q`** — as a channel, on EVERY input. -/
theorem quarterRotX_eq_conjH (dim Q A M rr r0 r1 : Nat) (hQ : Q < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    (ρ : DensityMat dim) :
    c_eval (quarterRotXComC dim Q A M rr r0 r1) ρ
      = conjBy (pad_u dim Q hMatrix)
          (c_eval (quarterRotZComC dim Q A M rr r0 r1) (conjBy (pad_u dim Q hMatrix) ρ)) := by
  have hmz : ∀ σ, c_eval (mzIntoComC dim A rr) (conjBy (pad_u dim Q hMatrix) σ)
      = conjBy (pad_u dim Q hMatrix) (c_eval (mzIntoComC dim A rr) σ) := fun σ =>
    (resourceLocal_c_eval_of_fresh hMatrix hQ _ (mzInto_fresh hQA hQrr) σ).symm
  have hpy : ∀ σ, c_eval (prepYComC dim A) (conjBy (pad_u dim Q hMatrix) σ)
      = conjBy (pad_u dim Q hMatrix) (c_eval (prepYComC dim A) σ) := fun σ =>
    (resourceLocal_c_eval_of_fresh hMatrix hQ _ (prepY_fresh hQA) σ).symm
  have hp1 : ∀ σ, c_eval (measP1ComC dim A M r1) (conjBy (pad_u dim Q hMatrix) σ)
      = conjBy (pad_u dim Q hMatrix) (c_eval (measP1ComC dim A M r1) σ) := fun σ =>
    (resourceLocal_c_eval_of_fresh hMatrix hQ _ (measP1_fresh hQA hQM hQr1) σ).symm
  simp only [quarterRotXComC, quarterRotZComC, c_eval_useq]
  rw [hmz, hpy, measP2_of_X dim Q A M r0 hQ, hp1, corrZ_of_X dim Q r0 hQr0,
      corrZ_of_X dim Q r1 hQr1, conjBy_padH_padH dim Q hQ]

/-! ### §9a  The junk is transparent to `Q`, and keeps other wires clean -/

/-- ★★ **`qrJunk` IS RESOURCE-LOCAL FOR ANY OPERATOR ON A WIRE IT DOES NOT TOUCH.**  This is
the transparency the sequence rule asks for, at every gate on the data wire. -/
theorem qrJunk_resourceLocal {dim A rr r0 r1 Q : Nat} (hQ : Q < dim)
    (hQA : Q ≠ A) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) :
    ResourceLocal (pad_u dim Q N) (qrJunk dim A rr r0 r1) := by
  intro σ
  show pad_u dim Q N * mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) σ) * (pad_u dim Q N)ᴴ
    = mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) (pad_u dim Q N * σ * (pad_u dim Q N)ᴴ))
  rw [mixOn_resourceLocal_of_comm _ (pad_u_disjoint_comm' dim Q r0 N σx hQr0) _,
      resourceLocal_c_eval_of_fresh N hQ _ (qrJunkCom_fresh hQA hQrr hQr1) σ]

/-- `qrJunk_resourceLocal` in `conjBy` form — the defeq `conjBy P σ ≡ P * σ * Pᴴ` is checked here
ONCE, so call sites close by `exact` without unifying through matrix products. -/
theorem qrJunk_conjBy_pad {dim A rr r0 r1 Q : Nat} (hQ : Q < dim)
    (hQA : Q ≠ A) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (σ : DensityMat dim) :
    conjBy (pad_u dim Q N) (qrJunk dim A rr r0 r1 σ)
      = qrJunk dim A rr r0 r1 (conjBy (pad_u dim Q N) σ) :=
  qrJunk_resourceLocal hQ hQA hQrr hQr0 hQr1 N σ

/-- A unitary that acts on ONE wire: `uc_eval U = pad_u Q N` for some `N`. -/
def OnWire {dim : Nat} (Q : Nat) (U : BaseUCom dim) : Prop :=
  ∃ N : Matrix (Fin 2) (Fin 2) ℂ, uc_eval U = pad_u dim Q N

theorem onWire_H (dim Q : Nat) : OnWire Q (BaseUCom.H Q : BaseUCom dim) :=
  ⟨hMatrix, uc_eval_H_eq dim Q⟩

theorem onWire_Rz (dim Q : Nat) (θ : ℝ) : OnWire Q (BaseUCom.Rz θ Q : BaseUCom dim) :=
  ⟨rotation 0 0 θ, rfl⟩

theorem onWire_seq {dim Q : Nat} {U₁ U₂ : BaseUCom dim} (h₁ : OnWire Q U₁) (h₂ : OnWire Q U₂) :
    OnWire Q (UCom.seq U₁ U₂) := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  exact ⟨N₂ * N₁, by
    show uc_eval U₂ * uc_eval U₁ = _
    rw [h₁, h₂, pad_u_mul_pad_u]⟩

/-- ★★ A resource-local junk commutes with every one-wire gate on its free wire. -/
theorem qrJunk_commutes_onWire {dim A rr r0 r1 Q : Nat} (hQ : Q < dim)
    (hQA : Q ≠ A) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    {U : BaseUCom dim} (hU : OnWire Q U) :
    JunkCommutesWith (qrJunk dim A rr r0 r1) (Com.embedU U) := by
  obtain ⟨N, hN⟩ := hU
  intro ρ
  show uc_eval U * qrJunk dim A rr r0 r1 ρ * (uc_eval U)ᴴ
    = qrJunk dim A rr r0 r1 (uc_eval U * ρ * (uc_eval U)ᴴ)
  rw [hN]
  exact qrJunk_resourceLocal hQ hQA hQrr hQr0 hQr1 N ρ

/-- ★★ **THE JUNK LEAVES EVERY WIRE IT DOES NOT TOUCH CLEAN.** -/
theorem qrJunk_keeps_clean {dim A rr r0 r1 : Nat} (hr0 : r0 < dim) {W : List Nat}
    (hW : ∀ w ∈ W, w < dim ∧ w ≠ A ∧ w ≠ rr ∧ w ≠ r0 ∧ w ≠ r1) :
    ∀ ρ, CleanOn dim W ρ → CleanOn dim W (qrJunk dim A rr r0 r1 ρ) := by
  intro ρ hρ
  show CleanOn dim W (mixOn dim r0 (c_eval (qrJunkCom dim A rr r1) ρ))
  refine cleanOn_of_resourceLocal_proj (fun w hw => ?_)
    (cleanOn_c_eval_of_fresh (fun w hw => (hW w hw).1) _
      (fun w hw => qrJunkCom_fresh (hW w hw).2.1 (hW w hw).2.2.1 (hW w hw).2.2.2.2) hρ)
  exact mixOn_resourceLocal_of_comm _ (proj_comm_padX dim r0 w false hr0 (Ne.symm (hW w hw).2.2.2.1))

/-- ★★ Cleanliness of `Q`-free wires survives `H_Q`. -/
theorem cleanOn_conjBy_pad {dim Q : Nat} (N : Matrix (Fin 2) (Fin 2) ℂ) {W : List Nat}
    (hQW : ∀ w ∈ W, Q ≠ w) {ρ : DensityMat dim} (hρ : CleanOn dim W ρ) :
    CleanOn dim W (conjBy (pad_u dim Q N) ρ) := by
  intro w hw
  exact suppAt_conjBy _ (pad_comm_proj dim Q w (hQW w hw) N false) (hρ w hw)

/-- ★★★★★★ **THE `X` LEAF: `quarterRotX` ENCAPSULATES `H_Q S_Q H_Q` ON CLEAN ANCILLAS** — with
the SAME junk as the `Z` leaf, because the junk never sees `Q`. -/
theorem quarterRotX_encapsulates (dim Q A M rr r0 r1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hrr : rr < dim) (hr0 : r0 < dim)
    (hr1 : r1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hQrr : Q ≠ rr) (hQr0 : Q ≠ r0) (hQr1 : Q ≠ r1)
    (hAM : A ≠ M) (hArr : A ≠ rr) (hAr0 : A ≠ r0) (hAr1 : A ≠ r1)
    (hMrr : M ≠ rr) (hMr0 : M ≠ r0) (hMr1 : M ≠ r1)
    (hrr0 : rr ≠ r0) (hrr1 : rr ≠ r1) (hr0r1 : r0 ≠ r1) :
    EncapsulatesGateOn [M, rr, r0, r1] (quarterRotXComC dim Q A M rr r0 r1)
      (UCom.seq (BaseUCom.H Q) (UCom.seq (BaseUCom.Rz (Real.pi / 2) Q) (BaseUCom.H Q)))
      (qrJunk dim A rr r0 r1) := by
  intro ρ hρ
  have hρ' : CleanOn dim [M, rr, r0, r1] (conjBy (pad_u dim Q hMatrix) ρ) :=
    cleanOn_conjBy_pad hMatrix (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption) hρ
  rw [quarterRotX_eq_conjH dim Q A M rr r0 r1 hQ hQA hQM hQrr hQr0 hQr1 ρ,
      quarterRotZ_encapsulates dim Q A M rr r0 r1 hQ hA hM hrr hr0 hr1 hQA hQM hQrr hQr0 hQr1
        hAM hArr hAr0 hAr1 hMrr hMr0 hMr1 hrr0 hrr1 hr0r1 _ hρ']
  -- ⚠ `c_eval_embedU_seq` must fire BEFORE `c_eval_embedU_rw`, or the outer `embedU (seq …)`
  -- becomes `conjBy (uc_eval (seq …))` and the closing unification computes matrices (whnf timeout)
  simp only [c_eval_embedU_seq, c_eval_useq_rw]
  simp only [c_eval_embedU_rw, uc_eval_H_eq]
  exact qrJunk_conjBy_pad hQ hQA hQrr hQr0 hQr1 hMatrix _

/-! ## §10 ★★★★★★ THREE QUARTER TURNS ARE ONE `H` — THE CELL

`S_Q · (H_Q S_Q H_Q) · S_Q = e^{iπ/4} · H_Q`, a 2×2 identity; `conjBy` kills the phase.  So the
`Z ; X ; Z` cell — three encapsulated gadgets chained by the sequence rule — encapsulates `H_Q`.
★ THE CELL'S JUNK IS THE COMPOSITE OF THE THREE LEAF JUNKS, and each is transparent to the next
gate because none of them sees `Q`. -/

/-- The phase: `S H S H S = ((1+i)·√2/2) · H`.  ⚠ Right-nested, the way `← conjBy_mul` leaves it. -/
theorem sMatrix_hMatrix_sMatrix_hMatrix_sMatrix :
    sMatrix * (hMatrix * (sMatrix * (hMatrix * sMatrix)))
      = ((1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2)) • hMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hMatrix, sMatrix, Complex.ext_iff]

theorem phase_unit : ((1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2))
    * star ((1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2)) = 1 := by
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hstar : star ((1 + Complex.I) * ((Real.sqrt 2 : ℂ) / 2))
      = (1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2) := by
    simp only [Complex.star_def, map_mul, map_add, map_one, Complex.conj_I, map_div₀,
               Complex.conj_ofReal, map_ofNat]
    ring
  rw [hstar]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq + ((1 - Complex.I ^ 2) / 4) * h2

theorem conjBy_SHSHS (dim Q : Nat) (σ : DensityMat dim) :
    conjBy (pad_u dim Q sMatrix) (conjBy (pad_u dim Q hMatrix) (conjBy (pad_u dim Q sMatrix)
      (conjBy (pad_u dim Q hMatrix) (conjBy (pad_u dim Q sMatrix) σ))))
      = conjBy (pad_u dim Q hMatrix) σ := by
  simp only [← conjBy_mul, pad_u_mul_pad_u]
  rw [sMatrix_hMatrix_sMatrix_hMatrix_sMatrix, pad_u_smul, conjBy_smul, phase_unit, one_smul]

/-- The composed gate the three leaves present, as `encapsulatesGateOn_seq` builds it. -/
noncomputable def hCellGate (dim Q : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.Rz (Real.pi / 2) Q)
    (UCom.seq (UCom.seq (BaseUCom.H Q) (UCom.seq (BaseUCom.Rz (Real.pi / 2) Q) (BaseUCom.H Q)))
              (BaseUCom.Rz (Real.pi / 2) Q))

/-- ★★★ **AND IT IS `H_Q`** — as a channel. -/
theorem c_eval_hCellGate (dim Q : Nat) (ρ : DensityMat dim) :
    c_eval (Com.embedU (hCellGate dim Q)) ρ = c_eval (Com.embedU (BaseUCom.H Q)) ρ := by
  simp only [hCellGate, c_eval_embedU_seq, c_eval_useq_rw]
  simp only [c_eval_embedU_rw, uc_eval_Rz_half_pi, uc_eval_H_eq]
  exact conjBy_SHSHS dim Q ρ

theorem onWire_hCellGate (dim Q : Nat) : OnWire Q (hCellGate dim Q) :=
  onWire_seq (onWire_Rz dim Q _)
    (onWire_seq (onWire_seq (onWire_H dim Q) (onWire_seq (onWire_Rz dim Q _) (onWire_H dim Q)))
      (onWire_Rz dim Q _))

/-- Replacing the gate by a channel-equal one. -/
theorem encapsulatesGateOn_congr_gate {dim : Nat} {W : List Nat} {Cp : BaseCom dim}
    {U U' : BaseUCom dim} {J : DensityMat dim → DensityMat dim}
    (h : EncapsulatesGateOn W Cp U J)
    (hU : ∀ ρ, c_eval (Com.embedU U) ρ = c_eval (Com.embedU U') ρ) :
    EncapsulatesGateOn W Cp U' J := by
  intro ρ hρ
  rw [← hU]
  exact h ρ hρ

/-- The cell's junk: three leaf junks, in execution order.  ⚠ ASSOCIATED AS THE SEQUENCE RULE
PRODUCES IT — `Z ; (X ; Z)` gives `(J₃ ∘ J₂) ∘ J₁`.  With the other bracketing the closing
unification is `qrJunk₃ ∘ qrJunk₂ =?= qrJunk₃`, which unfolds `qrJunk` into `c_eval` of the
junk gadget and times out at `whnf` — a bracketing mismatch, not a heavy proof. -/
noncomputable def hCellJunk (dim A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ : Nat) :
    DensityMat dim → DensityMat dim :=
  (qrJunk dim A₃ rr₃ r0₃ r1₃ ∘ qrJunk dim A₂ rr₂ r0₂ r1₂) ∘ qrJunk dim A₁ rr₁ r0₁ r1₁

/-- The cell, grouped by rotation: `Z ; (X ; Z)`. -/
noncomputable def hCellComC (dim Q M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ : Nat) :
    BaseCom dim :=
  Com.useq (quarterRotZComC dim Q A₁ M rr₁ r0₁ r1₁)
    (Com.useq (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) (quarterRotZComC dim Q A₃ M rr₃ r0₃ r1₃))

/-- ★★★★★★ **THE CELL ENCAPSULATES `H_Q`.**  Fourteen wires, pairwise distinct and in range; the
junk is the three leaf junks composed.  The wire set is the shared ladder ancilla and the nine
record slots — ⚠ the three rotation ancillas are NOT in it: each is reset by its own `mzInto`
and need not arrive clean. -/
theorem hCell_encapsulates (dim Q M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃ : Nat)
    (hlt : ∀ w ∈ [Q, M, A₁, rr₁, r0₁, r1₁, A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃], w < dim)
    (hnd : [Q, M, A₁, rr₁, r0₁, r1₁, A₂, rr₂, r0₂, r1₂, A₃, rr₃, r0₃, r1₃].Nodup) :
    EncapsulatesGateOn [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]
      (hCellComC dim Q M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃)
      (BaseUCom.H Q)
      (hCellJunk dim A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
             forall_eq] at hlt
  obtain ⟨hQ, hM, hA1, hrr1, hr01, hr11, hA2, hrr2, hr02, hr12, hA3, hrr3, hr03, hr13⟩ := hlt
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
             not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hQM, hQA1, hQrr1, hQr01, hQr11, hQA2, hQrr2, hQr02, hQr12, hQA3, hQrr3, hQr03, hQr13⟩,
          ⟨hMA1, hMrr1, hMr01, hMr11, hMA2, hMrr2, hMr02, hMr12, hMA3, hMrr3, hMr03, hMr13⟩,
          ⟨hA1rr1, hA1r01, hA1r11, hA1A2, hA1rr2, hA1r02, hA1r12, hA1A3, hA1rr3, hA1r03, hA1r13⟩,
          ⟨hrr1r01, hrr1r11, hrr1A2, hrr1rr2, hrr1r02, hrr1r12, hrr1A3, hrr1rr3, hrr1r03, hrr1r13⟩,
          ⟨hr01r11, hr01A2, hr01rr2, hr01r02, hr01r12, hr01A3, hr01rr3, hr01r03, hr01r13⟩,
          ⟨hr11A2, hr11rr2, hr11r02, hr11r12, hr11A3, hr11rr3, hr11r03, hr11r13⟩,
          ⟨hA2rr2, hA2r02, hA2r12, hA2A3, hA2rr3, hA2r03, hA2r13⟩,
          ⟨hrr2r02, hrr2r12, hrr2A3, hrr2rr3, hrr2r03, hrr2r13⟩,
          ⟨hr02r12, hr02A3, hr02rr3, hr02r03, hr02r13⟩,
          ⟨hr12A3, hr12rr3, hr12r03, hr12r13⟩,
          ⟨hA3rr3, hA3r03, hA3r13⟩,
          ⟨hrr3r03, hrr3r13⟩,
          hr03r13⟩ := hnd
  -- the three leaves
  have hZ1 := quarterRotZ_encapsulates dim Q A₁ M rr₁ r0₁ r1₁ hQ hA1 hM hrr1 hr01 hr11
    hQA1 hQM hQrr1 hQr01 hQr11 (Ne.symm hMA1) hA1rr1 hA1r01 hA1r11 hMrr1 hMr01 hMr11
    hrr1r01 hrr1r11 hr01r11
  have hX2 := quarterRotX_encapsulates dim Q A₂ M rr₂ r0₂ r1₂ hQ hA2 hM hrr2 hr02 hr12
    hQA2 hQM hQrr2 hQr02 hQr12 (Ne.symm hMA2) hA2rr2 hA2r02 hA2r12 hMrr2 hMr02 hMr12
    hrr2r02 hrr2r12 hr02r12
  have hZ3 := quarterRotZ_encapsulates dim Q A₃ M rr₃ r0₃ r1₃ hQ hA3 hM hrr3 hr03 hr13
    hQA3 hQM hQrr3 hQr03 hQr13 (Ne.symm hMA3) hA3rr3 hA3r03 hA3r13 hMrr3 hMr03 hMr13
    hrr3r03 hrr3r13 hr03r13
  have hmem4 : ∀ {a b c d w : Nat}, w ∈ [a, b, c, d] → w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro a b c d w hw
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hw
  -- `M` survives a leaf: by the leaf's encapsulation, the gate is `Q`-only and the junk keeps `M`
  have hM_X2 : ∀ ρ, CleanOn dim [M, rr₂, r0₂, r1₂] ρ
      → SuppAt dim M false (c_eval (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) ρ) := by
    intro ρ hρ
    rw [hX2 ρ hρ]
    refine (qrJunk_keeps_clean hr02 (W := [M]) (fun v hv => ?_) _
      (cleanOn_c_eval_embedU_of_fresh (fun v hv => ?_) _ (fun v hv => ?_)
        (fun v hv => ?_))) M (by simp)
    · rw [List.mem_singleton] at hv; rw [hv]; exact ⟨hM, hMA2, hMrr2, hMr02, hMr12⟩
    · rw [List.mem_singleton] at hv; rw [hv]; exact hM
    · rw [List.mem_singleton] at hv; rw [hv]
      simp [BaseUCom.is_fresh, BaseUCom.H, BaseUCom.Rz, Ne.symm hQM]
    · rw [List.mem_singleton] at hv; rw [hv]; exact hρ M (by simp)
  have hM_Z1 : ∀ ρ, CleanOn dim [M, rr₁, r0₁, r1₁] ρ
      → SuppAt dim M false (c_eval (quarterRotZComC dim Q A₁ M rr₁ r0₁ r1₁) ρ) := by
    intro ρ hρ
    rw [hZ1 ρ hρ]
    refine (qrJunk_keeps_clean hr01 (W := [M]) (fun v hv => ?_) _
      (cleanOn_c_eval_embedU_of_fresh (fun v hv => ?_) _ (fun v hv => ?_)
        (fun v hv => ?_))) M (by simp)
    · rw [List.mem_singleton] at hv; rw [hv]; exact ⟨hM, hMA1, hMrr1, hMr01, hMr11⟩
    · rw [List.mem_singleton] at hv; rw [hv]; exact hM
    · rw [List.mem_singleton] at hv; rw [hv]
      simp [BaseUCom.is_fresh, BaseUCom.Rz, Ne.symm hQM]
    · rw [List.mem_singleton] at hv; rw [hv]; exact hρ M (by simp)
  -- `X ; Z` on the last two rotations' wires
  have hXZ : EncapsulatesGateOn [M, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]
      (Com.useq (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) (quarterRotZComC dim Q A₃ M rr₃ r0₃ r1₃))
      (UCom.seq (UCom.seq (BaseUCom.H Q) (UCom.seq (BaseUCom.Rz (Real.pi / 2) Q) (BaseUCom.H Q)))
                (BaseUCom.Rz (Real.pi / 2) Q))
      (qrJunk dim A₃ rr₃ r0₃ r1₃ ∘ qrJunk dim A₂ rr₂ r0₂ r1₂) := by
    refine encapsulatesGateOn_seq hX2 hZ3
      (qrJunk_commutes_onWire hQ hQA2 hQrr2 hQr02 hQr12 (onWire_Rz dim Q _))
      (fun ρ hρ => cleanOn_mono (fun w hw => by
        rcases hmem4 hw with rfl | rfl | rfl | rfl <;> simp) hρ)
      (fun ρ hρ => ?_)
    have hM' := hM_X2 ρ (cleanOn_mono (fun w hw => by
        rcases hmem4 hw with rfl | rfl | rfl | rfl <;> simp) hρ)
    have hrr3' : SuppAt dim rr₃ false (c_eval (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) ρ) :=
      suppAt_c_eval_of_fresh hrr3 _
        (quarterRotX_fresh (Ne.symm hQrr3) (Ne.symm hA2rr3) (Ne.symm hMrr3) (Ne.symm hrr2rr3)
          (Ne.symm hr02rr3) (Ne.symm hr12rr3)) (hρ rr₃ (by simp))
    have hr03' : SuppAt dim r0₃ false (c_eval (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) ρ) :=
      suppAt_c_eval_of_fresh hr03 _
        (quarterRotX_fresh (Ne.symm hQr03) (Ne.symm hA2r03) (Ne.symm hMr03) (Ne.symm hrr2r03)
          (Ne.symm hr02r03) (Ne.symm hr12r03)) (hρ r0₃ (by simp))
    have hr13' : SuppAt dim r1₃ false (c_eval (quarterRotXComC dim Q A₂ M rr₂ r0₂ r1₂) ρ) :=
      suppAt_c_eval_of_fresh hr13 _
        (quarterRotX_fresh (Ne.symm hQr13) (Ne.symm hA2r13) (Ne.symm hMr13) (Ne.symm hrr2r13)
          (Ne.symm hr02r13) (Ne.symm hr12r13)) (hρ r1₃ (by simp))
    intro w hw
    rcases hmem4 hw with rfl | rfl | rfl | rfl
    exacts [hM', hrr3', hr03', hr13']
  -- `Z ; (X ; Z)`
  have hall : EncapsulatesGateOn [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]
      (hCellComC dim Q M A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃)
      (hCellGate dim Q)
      (hCellJunk dim A₁ rr₁ r0₁ r1₁ A₂ rr₂ r0₂ r1₂ A₃ rr₃ r0₃ r1₃) := by
    unfold hCellComC hCellGate hCellJunk
    refine encapsulatesGateOn_seq hZ1 hXZ
      (qrJunk_commutes_onWire hQ hQA1 hQrr1 hQr01 hQr11
        (onWire_seq (onWire_seq (onWire_H dim Q) (onWire_seq (onWire_Rz dim Q _) (onWire_H dim Q)))
          (onWire_Rz dim Q _)))
      (fun ρ hρ => cleanOn_mono (fun w hw => by
        rcases hmem4 hw with rfl | rfl | rfl | rfl <;> simp) hρ)
      (fun ρ hρ => ?_)
    have hM' := hM_Z1 ρ (cleanOn_mono (fun w hw => by
        rcases hmem4 hw with rfl | rfl | rfl | rfl <;> simp) hρ)
    have hfr : ∀ w, w ≠ Q → w ≠ A₁ → w ≠ M → w ≠ rr₁ → w ≠ r0₁ → w ≠ r1₁ → w < dim
        → w ∈ [M, rr₁, r0₁, r1₁, rr₂, r0₂, r1₂, rr₃, r0₃, r1₃]
        → SuppAt dim w false (c_eval (quarterRotZComC dim Q A₁ M rr₁ r0₁ r1₁) ρ) :=
      fun w h1 h2 h3 h4 h5 h6 hw hmem =>
        suppAt_c_eval_of_fresh hw _ (quarterRotZ_fresh h1 h2 h3 h4 h5 h6) (hρ w hmem)
    have hrr2' := hfr rr₂ (Ne.symm hQrr2) (Ne.symm hA1rr2) (Ne.symm hMrr2) (Ne.symm hrr1rr2)
      (Ne.symm hr01rr2) (Ne.symm hr11rr2) hrr2 (by simp)
    have hr02' := hfr r0₂ (Ne.symm hQr02) (Ne.symm hA1r02) (Ne.symm hMr02) (Ne.symm hrr1r02)
      (Ne.symm hr01r02) (Ne.symm hr11r02) hr02 (by simp)
    have hr12' := hfr r1₂ (Ne.symm hQr12) (Ne.symm hA1r12) (Ne.symm hMr12) (Ne.symm hrr1r12)
      (Ne.symm hr01r12) (Ne.symm hr11r12) hr12 (by simp)
    have hrr3' := hfr rr₃ (Ne.symm hQrr3) (Ne.symm hA1rr3) (Ne.symm hMrr3) (Ne.symm hrr1rr3)
      (Ne.symm hr01rr3) (Ne.symm hr11rr3) hrr3 (by simp)
    have hr03' := hfr r0₃ (Ne.symm hQr03) (Ne.symm hA1r03) (Ne.symm hMr03) (Ne.symm hrr1r03)
      (Ne.symm hr01r03) (Ne.symm hr11r03) hr03 (by simp)
    have hr13' := hfr r1₃ (Ne.symm hQr13) (Ne.symm hA1r13) (Ne.symm hMr13) (Ne.symm hrr1r13)
      (Ne.symm hr01r13) (Ne.symm hr11r13) hr13 (by simp)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hM', hrr2', hr02', hr12', hrr3', hr03', hr13']
  exact encapsulatesGateOn_congr_gate hall (c_eval_hCellGate dim Q)

end FormalRV.QParamPPM.QuarterRotEncapsulation
