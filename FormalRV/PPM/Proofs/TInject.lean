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
import FormalRV.PPM.Proofs.QuarterRotGadget

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.TInject

open FormalRV.Framework
open FormalRV.BQAlgo
open Complex
open Matrix
open FormalRV.PPM.Proofs.QuarterRotLift
open FormalRV.PPM.Proofs.QuarterRotGadget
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

end FormalRV.PPM.Proofs.TInject
