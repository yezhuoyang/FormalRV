/-
  FormalRV.PPM.Proofs.TInject
  ───────────────────────────
  **THE `|T⟩` PREPARATION, FROM THE GATES THE COMPILER ACTUALLY EMITS.**

  ⚠⚠ WHY THIS FILE EXISTS.  An audit of the magic-state subsystem found that **no theorem anywhere
  in the tree mentions `injectTRot`**, the parametric π/8 gadget — it has a definition, one call
  site, four docstrings, and zero proofs.  `prepMagic .tState` likewise has no correctness theorem,
  where the `|Y+⟩` case has `QuarterRotGadget.prep_gives_Yproj` and `prep_gates_are_prepY`.

  ⚠⚠ AND IT IS LOAD-BEARING, WHICH I INITIALLY GOT WRONG.  I ran an instruction census that bucketed
  every `prepare` line together and concluded the corpus used no magic states.  It does:
  `10_DJ.qppm` has **7** `prepare |T>` (all inside `MAJ`, matching its declared `magicT: 7`) and
  `20_Grover.qppm` has **28** (14 in `andChain`, 14 in `andChainRev`).  A tally that drops the
  distinguishing field reads as evidence — the species is the field that matters here.

  ## ★ WHAT THIS FILE DOES

  The `|Y+⟩` half of the corpus is proved end-to-end (`QuarterRotAssembly.quarterRotZCom_is_S`).
  This starts the `|T⟩` half at the same place that one started: identify the EMITTED gates with the
  matrix they are supposed to be, so every later theorem is about the compiler's output and not a
  look-alike.

      prepCirc .tState  =  H ; tGate           tGate = T† ; Z ; S†      (ToCirc §2)
                        ⇒  S†·Z·T†·H  =  T·H
-/
import FormalRV.PPM.Proofs.GeneralAxisRotation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.TInject

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.PPM.Proofs.QuarterRotGadget
open FormalRV.PPM.Proofs.GeneralAxisRotation
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE `T` GATE AND THE STATE IT PREPARES -/

/-- `T = diag(1, e^{iπ/4})`, in RECTANGULAR form.

⚠ WRITTEN AS `√2/2 + i√2/2` RATHER THAN `exp(iπ/4)` ON PURPOSE.  `simp` normalises the exponential's
argument (`((π/4 : ℝ) : ℂ)` becomes `↑π * (1/4)`), so a lemma stated in the exponential form stops
firing inside an `ext`/`fin_cases` entry computation.  `tMatrix2_eq_exp` pins the two together, so
the rectangular definition cannot quietly become a different matrix. -/
noncomputable def tMatrix2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I]

/-- `|T⟩ = T·H|0⟩`, so the preparation unitary is `T·H`. -/
noncomputable def prepT : Matrix (Fin 2) (Fin 2) ℂ := tMatrix2 * hMatrix

theorem exp_pi_quarter_I :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem exp_neg_pi_quarter_I :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- ⚠ THE PIN: the rectangular definition IS `diag(1, e^{iπ/4})`. -/
theorem tMatrix2_eq_exp :
    tMatrix2 = !![1, 0; 0, Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)] := by
  rw [exp_pi_quarter_I]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tMatrix2]

/-- `Rz(−π/2²)` is `T†` exactly. -/
theorem rot_tdgGate : rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (2 : Nat))) = tMatrix2ᴴ := by
  rw [show (-(Real.pi / (2 : ℝ) ^ (2 : Nat))) = (-(Real.pi / 4) : ℝ) by norm_num,
      rotation_phase, exp_neg_pi_quarter_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tMatrix2, Matrix.conjTranspose_apply] <;> ring

/-- ★★★ **`S† · Z · T† = T`** — the 2×2 identity behind the emitted `tGate`.
★ Needs only `i² = −1`; no `√2` fact at all, because the two `√2/2`s never multiply. -/
theorem sdg_z_tdg : sMatrix2ᴴ * σz * tMatrix2ᴴ = tMatrix2 := by
  have hc2 : (starRingEnd ℂ) 2 = 2 := by
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sMatrix2, tMatrix2, σz, Matrix.conjTranspose_apply, Matrix.mul_apply,
          Fin.sum_univ_two, hc2] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-! ## §2 ★★★★★★ **THE EMITTED PREPARATION IS `T·H`** -/

/-- The `Com` that `toBaseCom` produces for `prepCirc .tState`: `H ; Rz(−π/2²) ; Rz(−π/2⁰) ;
Rz(−π/2¹)`. -/
noncomputable def prepTCom (dim A : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H A))
    (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (2 : Nat))) A))
      (Com.useq (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A))
                (Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A))))

/-- ★★★★★ **THE EMITTED GATES REALLY ARE `T·H`.**  ⚠ Three of them are `Rz`s and NONE is
Hermitian, so this is a genuine product, not a symmetric sandwich. -/
theorem prep_gates_are_prepT (dim A : Nat) :
    pad_u dim A sMatrix2ᴴ * (pad_u dim A σz * (pad_u dim A tMatrix2ᴴ * pad_u dim A hMatrix))
      = pad_u dim A prepT := by
  rw [pad_u_mul_pad_u, pad_u_mul_pad_u, pad_u_mul_pad_u, prepT]
  congr 1
  conv_rhs => rw [← sdg_z_tdg]
  simp only [Matrix.mul_assoc]

/-- ★★★★★★ **THE PREPARATION, AS A CHANNEL.** -/
theorem prepTCom_channel (dim A : Nat) (ρ : DensityMat dim) :
    c_eval (prepTCom dim A) ρ = pad_u dim A prepT * ρ * (pad_u dim A prepT)ᴴ := by
  show uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A : BaseUCom dim)
        * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A : BaseUCom dim)
          * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (2 : Nat))) A : BaseUCom dim)
            * (uc_eval (BaseUCom.H A : BaseUCom dim) * ρ
              * (uc_eval (BaseUCom.H A : BaseUCom dim))ᴴ)
            * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (2 : Nat))) A : BaseUCom dim))ᴴ)
          * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : Nat))) A : BaseUCom dim))ᴴ)
        * (uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (1 : Nat))) A : BaseUCom dim))ᴴ = _
  rw [MeasPChannel.uc_eval_H_pad, uc_eval_Rz_pad, uc_eval_Rz_pad, uc_eval_Rz_pad,
      rot_tdgGate, rot_zGate, rot_sdgGate]
  rw [← prep_gates_are_prepT dim A]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

#print axioms rot_tdgGate
#print axioms sdg_z_tdg
#print axioms prep_gates_are_prepT
#print axioms prepTCom_channel


/-! ## §3 ★★★★★★ **THE `|T⟩` INVARIANT — the analogue of `Y = +1`**

★★★ The `|Y+⟩` development describes its ancilla by an INVARIANT (`Y_A = +1`) rather than by a
vector, which is what let every theorem lift to arbitrary `dim` and arbitrary wires
(`QuarterRotLift` §10).  §3 does the same for `|T⟩`.

`|T⟩ = T·H|0⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` sits in the XY plane of the Bloch sphere at 45°, so it is
the `+1` eigenvector of

    tAxis = (X + Y)/√2

which is a self-adjoint involution exactly as `Y` is — `(X+Y)²/2 = (X² + XY + YX + Y²)/2 = 1`,
because `X` and `Y` ANTICOMMUTE.  ★ That is the whole reason the same projector calculus applies. -/

theorem sqrt2_half_sq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
  have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have : ((Real.sqrt 2 / 2 : ℝ)) * ((Real.sqrt 2 / 2 : ℝ)) = 1 / 2 := by
    field_simp
    linear_combination h
  rw [← Complex.ofReal_mul, this]
  norm_num

/-- The axis `|T⟩` is the `+1` eigenvector of: `(X + Y)/√2`. -/
noncomputable def tAxis2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (σx + σy)

theorem tAxis2_herm : tAxis2ᴴ = tAxis2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tAxis2, σx, σy, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply]

theorem tAxis2_invol : tAxis2 * tAxis2 = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast h
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    push_cast
    rw [div_pow, h2]
    norm_num
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tAxis2, σx, σy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.add_apply, Matrix.one_apply] <;>
    ring_nf <;>
    (try simp only [Complex.I_sq, h3, h2, hhalf]) <;>
    (try ring_nf) <;>
    first
      | rfl
      | ring
      | linear_combination h2 / 2 - hhalf
      | linear_combination hhalf
      | linear_combination -hhalf
      | linear_combination h2 / 2
      | linear_combination -h2 / 2

/-- The `T` axis at a wire, as an `SAInv` — so the whole projector calculus applies. -/
noncomputable def padT (dim q : Nat) (h : q < dim) : SAInv dim where
  op := pad_u dim q tAxis2
  herm := by rw [pad_u_conjTranspose, tAxis2_herm]
  invol := by rw [pad_u_mul_pad_u, tAxis2_invol, pad_u_one h]

/-- ★★★ **THE 2×2 CORE: the `T` axis fixes the prepared column.**  `tAxis · (T·H) · |0⟩⟨0|
= (T·H) · |0⟩⟨0|` — the `|0⟩` column of `T·H` IS `|T⟩`, and `tAxis` fixes it. -/
theorem tAxis_fixes_prepT : tAxis2 * (prepT * proj0) = prepT * proj0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast h
  have hhalf : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    push_cast
    rw [div_pow, h2]
    norm_num
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tAxis2, prepT, tMatrix2, hMatrix, σx, σy, proj0, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, Matrix.add_apply] <;>
    ring_nf <;>
    (try simp only [Complex.I_sq, h3, h2, hhalf]) <;>
    (try ring_nf) <;>
    first
      | rfl
      | ring
      | linear_combination h2 / 2 - hhalf
      | linear_combination hhalf
      | linear_combination -hhalf
      | linear_combination h2 / 2
      | linear_combination -h2 / 2

#print axioms tAxis2_invol
#print axioms tAxis_fixes_prepT


/-! ## §4 ★★★★★★ **THE ANCILLA ALGEBRA FOR `|T⟩` — and why it is NOT the `|Y+⟩` one**

★★★ For `|Y+⟩` the two `X_A` outcomes contribute scalars `∓i`, of EQUAL modulus — which is why
`QuarterRotGadget.branchScalar_normSq` gives `1/2` on all four branches and the quarter rotation is
deterministic.  For `|T⟩` they are

    b = false :  −i·tan(π/8) = −i(√2 − 1)          b = true :  +i·cot(π/8) = +i(√2 + 1)

⚠⚠ **DIFFERENT MODULI.**  That is not an artefact: T-injection genuinely is probabilistic, the two
outcomes deliver `T` and `T†`, and the `.qppm`'s `when m[0]: <nested quarterRot>` exists precisely to
repair the branch that delivered the wrong one (`S·T† = T`).  A development that assumed equal
weights here — as the `|Y+⟩` one may — would be wrong on half the outcomes.

★ `tan(π/8) = √2 − 1` and `cot(π/8) = √2 + 1`, which is why the scalars are algebraic and the entry
computation stays in `ℚ(√2, i)` with no transcendental left. -/

/-- The `+1` eigenprojector of the `T` axis — `|T⟩⟨T|`. -/
noncomputable def projTplus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + tAxis2)

/-- The scalar the `X_A` outcome contributes.  ⚠ NOT of unit modulus, unlike the `|Y+⟩` case. -/
noncomputable def tAncScalar (b : Bool) : ℂ :=
  if b then Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) + 1)
       else -(Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) - 1))

/-- ★★★★★★ **THE `|T⟩` ANALOGUE OF `QuarterRotLift.padX_z_padY`.** -/
theorem projX_z_projT (b : Bool) :
    projXb b * σz * projTplus = tAncScalar b • (projXb b * projTplus) := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    have h : ((Real.sqrt 2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    exact_mod_cast h
  have hs : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by push_cast; ring
  cases b <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [projXb, projTplus, tAxis2, tAncScalar, σx, σy, σz, hs, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply] <;>
        ring_nf <;>
        (try simp only [Complex.I_sq, h2]) <;>
        (try ring_nf) <;>
        first
          | rfl
          | ring
          | linear_combination h2
          | linear_combination -h2
          | linear_combination h2 / 2
          | linear_combination -h2 / 2
          | linear_combination h2 / 4
          | linear_combination -h2 / 4
          | linear_combination Complex.I * h2 / 4
          | linear_combination -(Complex.I * h2) / 4
          | linear_combination Complex.I * h2 / 2
          | linear_combination -(Complex.I * h2) / 2

#print axioms projX_z_projT


/-! ## §5 ★★★★★★ **THE `|T⟩` BRANCH, BEFORE THE CORRECTIONS**

★ A direct mirror of `GeneralAxisRotation.gen_branch_pre`, with `padY → padT` and
`ancScalar → tAncScalar`.  The measurement half of the T block is IDENTICAL to the quarter
rotation's (`10_DJ.qppm:259-271`: `measure D Z anc[0]` then `measure X anc[0]`), so the only thing
that changes is the ancilla scalar — which §4 supplies. -/

theorem padT0_eq (dim A : Nat) (hA : A < dim) :
    pad_u dim A projTplus = (padT dim A hA).proj false := by
  show pad_u dim A ((1 / 2 : ℂ) • (1 + tAxis2))
      = (1 / 2 : ℂ) • ((1 : Square dim) + pad_u dim A tAxis2)
  rw [pad_u_smul, pad_u_add, pad_u_one hA]

/-- The padded `|T⟩` ancilla algebra, at a general data axis. -/
theorem axis_x_z_t (dim A : Nat) (hA : A < dim) (D : Square dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D * pad_u dim A M = pad_u dim A M * D) (b : Bool) :
    pad_u dim A (projXb b) * (D * pad_u dim A σz) * pad_u dim A projTplus
      = tAncScalar b • (D * pad_u dim A (projXb b * projTplus)) := by
  have hcomm : pad_u dim A (projXb b) * D = D * pad_u dim A (projXb b) := (hDA _).symm
  calc pad_u dim A (projXb b) * (D * pad_u dim A σz) * pad_u dim A projTplus
      = (pad_u dim A (projXb b) * D) * (pad_u dim A σz * pad_u dim A projTplus) := by
        simp only [Matrix.mul_assoc]
    _ = D * (pad_u dim A (projXb b) * (pad_u dim A σz * pad_u dim A projTplus)) := by
        rw [hcomm]; simp only [Matrix.mul_assoc]
    _ = D * pad_u dim A (projXb b * σz * projTplus) := by
        rw [pad_u_mul_pad_u, pad_u_mul_pad_u, Matrix.mul_assoc]
    _ = D * pad_u dim A (tAncScalar b • (projXb b * projTplus)) := by
        rw [projX_z_projT]
    _ = tAncScalar b • (D * pad_u dim A (projXb b * projTplus)) := by
        rw [pad_u_smul, Matrix.mul_smul]

/-- ★★★★★★ **THE `|T⟩` BRANCH, BEFORE THE CORRECTIONS.** -/
theorem tBranch_pre (dim A : Nat) (hA : A < dim) (D : SAInv dim)
    (hDA : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, D.op * pad_u dim A M = pad_u dim A M * D.op)
    (b0 b1 : Bool) :
    (padX dim A hA).proj b1 * (axisWith dim A hA D (hDA σz)).proj b0
        * (padT dim A hA).proj false
      = (1 / 2 : ℂ) • (((1 : Square dim) + (zzSign b0 * tAncScalar b1) • D.op)
          * ((padX dim A hA).proj b1 * (padT dim A hA).proj false)) := by
  have hzz : (axisWith dim A hA D (hDA σz)).proj b0
      = (1 / 2 : ℂ) • ((1 : Square dim) + zzSign b0 • (D.op * pad_u dim A σz)) := by
    cases b0
    · show (1 / 2 : ℂ) • ((1 : Square dim) + D.op * pad_u dim A σz) = _
      rw [zzSign, if_neg (by decide), one_smul]
    · show (1 / 2 : ℂ) • ((1 : Square dim) + -(D.op * pad_u dim A σz)) = _
      rw [zzSign, if_pos (by decide), neg_one_smul]
  have hkey : (padX dim A hA).proj b1 * (D.op * pad_u dim A σz) * (padT dim A hA).proj false
      = tAncScalar b1 • (D.op * ((padX dim A hA).proj b1 * (padT dim A hA).proj false)) := by
    have h := axis_x_z_t dim A hA D.op hDA b1
    rw [← pad_u_mul_pad_u] at h
    rw [padXb_eq dim A hA b1, padT0_eq dim A hA] at h
    exact h
  rw [hzz]
  calc (padX dim A hA).proj b1
          * ((1 / 2 : ℂ) • ((1 : Square dim) + zzSign b0 • (D.op * pad_u dim A σz)))
          * (padT dim A hA).proj false
      = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padT dim A hA).proj false
          + zzSign b0 • ((padX dim A hA).proj b1 * (D.op * pad_u dim A σz)
              * (padT dim A hA).proj false)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = (1 / 2 : ℂ) • ((padX dim A hA).proj b1 * (padT dim A hA).proj false
          + (zzSign b0 * tAncScalar b1) • (D.op
              * ((padX dim A hA).proj b1 * (padT dim A hA).proj false))) := by
        rw [hkey, smul_smul]
    _ = _ := by
        rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

#print axioms padT0_eq
#print axioms tBranch_pre

end FormalRV.PPM.Proofs.TInject
