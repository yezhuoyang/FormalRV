/-
  **GENERALISING `unaryQROMSegCoh` FROM `d = 2` TO A GENERIC DEPTH.**

  `SegCohD2Run.unaryQROMSegCoh_row_at_d2` is pinned at `d = 2`, `dim = 10` by `ctx2`/`env2`.
  This file lifts the CIRCUIT half of that proof off the point:

  * §1  every per-level lemma at a GENERIC `dim` and generic wires — `vUg_basis`, `bodyMg_basis`,
        `branch0g`/`branch1g`, `recC1g`–`recC5g`, and `block_run_g`.
  * §2  the mask algebra the record band needs: `mixAppend` (`allMasks (a ++ b)` factorises).
  * §3  `segChan`, the depth-`d` channel, and `segChan_run` — **THE INDUCTION ON THE RECURSION
        DEPTH**, generic in `d`, `dim`, the control wire, the record base and the layout.
  * §4  the control: at the `d = 2` point `segChan` IS `lkSegC` as a channel, and `segChan_run`
        REPROVES `SegCohD2Run.seg_run`.
-/
import FormalRV.Examples.Lookup.SegCohD2Run
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.SegCohGeneric

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §1 THE PER-LEVEL LEMMA, AT A GENERIC `dim` -/

/-- the unitary prefix of one measure-uncompute block, at any `dim`. -/
noncomputable def vUg (dim an ct ad tg : Nat) : Square dim :=
  uc_eval (BaseUCom.CNOT ct an : BaseUCom dim) *
    (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim) *
      (uc_eval (BaseUCom.CNOT ct an : BaseUCom dim) *
        (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim)
          * uc_eval (BaseUCom.CCX ct ad an : BaseUCom dim))))

theorem vUg_basis (dim an ct ad tg : Nat)
    (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg)
    (f : Nat → Bool) (hf : f an = false) :
    vUg dim an ct ad tg * f_to_vec dim f
      = f_to_vec dim (update (update f tg (xor (f tg) (f ct))) an (f ct && f ad)) := by
  simp only [vUg, Matrix.mul_assoc]
  rw [f_to_vec_CCX dim ct ad an f hct had han h1 h2 h3]
  rw [f_to_vec_CNOT_proved dim an tg _ han htg h4]
  rw [f_to_vec_CNOT_proved dim ct an _ hct han h2]
  rw [f_to_vec_CNOT_proved dim an tg _ han htg h4]
  rw [f_to_vec_CNOT_proved dim ct an _ hct han h2]
  have k1 := h1; have k2 := h2; have k3 := h3; have k4 := h4; have k5 := h5; have k6 := h6
  have j1 := Ne.symm h1; have j2 := Ne.symm h2; have j3 := Ne.symm h3
  have j4 := Ne.symm h4; have j5 := Ne.symm h5; have j6 := Ne.symm h6
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  by_cases hia : i = an
  · subst hia
    rcases hc : f ct <;> rcases hd : f ad <;>
      simp [update, hf, hc, hd, k1, k2, k3, k4, k5, k6, j1, j2, j3, j4, j5, j6]
  · by_cases hit : i = tg
    · subst hit
      rcases hc : f ct <;> rcases hd : f ad <;> rcases ht : f i <;>
        simp [update, hf, hc, hd, ht, hia, k1, k2, k3, k4, k5, k6, j1, j2, j3, j4, j5, j6]
    · simp [update, hia, hit]

/-- the matrix of the `when` body `H ad ; CX ct ad ; H ad ; X an`, at any `dim`. -/
noncomputable def bodyMg (dim an ct ad : Nat) : Square dim :=
  uc_eval (BaseUCom.X an : BaseUCom dim) * uc_eval (BaseUCom.CZ ct ad : BaseUCom dim)

theorem bodyMg_basis (dim an ct ad : Nat) (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (h1 : ct ≠ ad) (f : Nat → Bool) :
    bodyMg dim an ct ad * f_to_vec dim f
      = (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec dim (update f an (!f an)) := by
  simp only [bodyMg, Matrix.mul_assoc]
  rw [f_to_vec_CZ dim ct ad hct had h1 f, Matrix.mul_smul, f_to_vec_X_uc_eval dim an han f]

theorem branch0g (dim an ct ad tg : Nat)
    (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg) :
    BaseUCom.proj an dim false
        * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUg dim an ct ad tg * BaseUCom.proj an dim false))
      = SegCohD2Run.hh • (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj an dim false) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vUg_basis dim an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6 f hfa,
        f_to_vec_H_uc_eval dim an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_CNOT_proved dim ct tg f hct htg h5]
      rw [update_eq, update_idem, update_idem]
      rw [proj_false_on_f_to_vec dim an han (update (update f tg (xor (f tg) (f ct))) an false),
        proj_false_on_f_to_vec dim an han (update (update f tg (xor (f tg) (f ct))) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, add_zero]
      rw [show update (update f tg (xor (f tg) (f ct))) an false
            = update f tg (xor (f tg) (f ct)) from by
          rw [show (false : Bool) = (update f tg (xor (f tg) (f ct))) an from by
            rw [update_neq _ _ _ _ h4, hfa], update_self]]
      rfl

theorem branch1g (dim an ct ad tg : Nat)
    (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg) :
    BaseUCom.proj an dim true
        * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUg dim an ct ad tg * BaseUCom.proj an dim false))
      = SegCohD2Run.hh • (bodyMg dim an ct ad
          * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj an dim false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vUg_basis dim an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6 f hfa,
        f_to_vec_H_uc_eval dim an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_CNOT_proved dim ct tg f hct htg h5]
      rw [update_eq, update_idem, update_idem]
      rw [proj_true_on_f_to_vec dim an han (update (update f tg (xor (f tg) (f ct))) an false),
        proj_true_on_f_to_vec dim an han (update (update f tg (xor (f tg) (f ct))) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, zero_add]
      rw [bodyMg_basis dim an ct ad han hct had h1 (update f tg (xor (f tg) (f ct)))]
      rw [update_neq _ _ _ _ h5, update_neq _ _ _ _ h6,
        update_neq _ _ _ _ h4, hfa]
      simp only [Bool.not_false]
      rw [smul_smul]
      congr 1
      show _ = ((Real.sqrt 2 : ℂ) / 2) * _
      ring

/-! ### the record-wire identities, generic -/

section Rec
variable (dim an ct ad tg r : Nat)

theorem recC3g (hct : ct < dim) (htg : tg < dim) (hr : r < dim) (h5 : ct ≠ tg) (hrt : r ≠ tg) :
    BaseUCom.proj r dim false
        * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false)
      = uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved dim ct tg f hct htg h5,
        proj_false_on_f_to_vec dim r hr, update_neq _ _ _ _ hrt, hfr]
      simp

theorem recC4g (hct : ct < dim) (htg : tg < dim) (hr : r < dim) (h5 : ct ≠ tg) (hrt : r ≠ tg) :
    BaseUCom.proj r dim true
        * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false) = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved dim ct tg f hct htg h5,
        proj_true_on_f_to_vec dim r hr, update_neq _ _ _ _ hrt, hfr]
      simp

theorem recC1g (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (h5 : ct ≠ tg) (hrt : r ≠ tg) (hra : r ≠ an) :
    BaseUCom.proj r dim true
        * (uc_eval (BaseUCom.X r : BaseUCom dim)
            * (bodyMg dim an ct ad
                * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false)))
      = uc_eval (BaseUCom.X r : BaseUCom dim)
          * (bodyMg dim an ct ad
              * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (update f tg (xor (f tg) (f ct))) an
            (!(update f tg (xor (f tg) (f ct))) an)) r = false := by
        rw [update_neq _ _ _ _ hra, update_neq _ _ _ _ hrt, hfr]
      rw [f_to_vec_CNOT_proved dim ct tg f hct htg h5,
        bodyMg_basis dim an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval dim r hr, proj_true_on_f_to_vec dim r hr,
        update_eq, hg]
      simp

theorem recC2g (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (h5 : ct ≠ tg) (hrt : r ≠ tg) (hra : r ≠ an) :
    BaseUCom.proj r dim false
        * (uc_eval (BaseUCom.X r : BaseUCom dim)
            * (bodyMg dim an ct ad
                * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * BaseUCom.proj r dim false)))
      = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (update f tg (xor (f tg) (f ct))) an
            (!(update f tg (xor (f tg) (f ct))) an)) r = false := by
        rw [update_neq _ _ _ _ hra, update_neq _ _ _ _ hrt, hfr]
      rw [f_to_vec_CNOT_proved dim ct tg f hct htg h5,
        bodyMg_basis dim an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval dim r hr, proj_false_on_f_to_vec dim r hr,
        update_eq, hg]
      simp

/-- ⚠ the `when` body's `CZ` is a RELATIVE phase; this is the identity that cancels it. -/
theorem recC5g (han : an < dim) (hct : ct < dim) (had : ad < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) :
    bodyMg dim an ct ad * (uc_eval (BaseUCom.X r : BaseUCom dim) * bodyMg dim an ct ad)
      = uc_eval (BaseUCom.X r : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [bodyMg_basis dim an ct ad han hct had h1 f, Matrix.mul_smul,
    f_to_vec_X_uc_eval dim r hr, Matrix.mul_smul]
  rw [show update (update f an (!f an)) r (!(update f an (!f an)) r)
        = update (update f r (!f r)) an (!f an) from by
      rw [update_neq f an r (!f an) hra]
      exact update_comm f an r (!f an) (!f r) (Ne.symm hra)]
  rw [bodyMg_basis dim an ct ad han hct had h1, smul_smul]
  rw [update_neq _ _ _ _ h2, update_neq _ _ _ _ (Ne.symm hrc),
    update_neq _ _ _ _ h3, update_neq _ _ _ _ (Ne.symm hrd),
    update_eq, Bool.not_not]
  have hfin : update (update (update f r (!f r)) an (!f an)) an (f an) = update f r (!f r) := by
    rw [update_idem]
    have hx : (update f r (!f r)) an = f an := update_neq f r an (!f r) (Ne.symm hra)
    rw [← hx, update_self]
  rw [hfin, f_to_vec_X_uc_eval dim r hr f]
  cases hb : (f ct && f ad) <;> simp

end Rec

/-! ### density bookkeeping, generic -/

theorem cEval_embedU_pureg (dim : Nat) (U : BaseUCom dim) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (v * vᴴ) = (uc_eval U * v) * (uc_eval U * v)ᴴ := by
  show uc_eval U * (v * vᴴ) * (uc_eval U)ᴴ = _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem outerSmulg (dim : Nat) (k : ℂ) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (k • x) * (k • x)ᴴ = (k * (starRingEnd ℂ) k) • (x * xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem outerOfMulg (dim : Nat) (P : Matrix (Fin (2 ^ dim)) (Fin (2 ^ dim)) ℂ) (hP : Pᴴ = P)
    (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    (P * x) * (P * x)ᴴ = P * (x * xᴴ) * P := by
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

theorem cEvalMeasPure1g (dim m : Nat) (T E : BaseCom dim) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ)
      = c_eval T ((BaseUCom.proj m dim true * x) * (BaseUCom.proj m dim true * x)ᴴ)
        + c_eval E ((BaseUCom.proj m dim false * x) * (BaseUCom.proj m dim false * x)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose,
    ← outerOfMulg dim _ (BaseUCom.proj_conjTranspose m dim true) x,
    ← outerOfMulg dim _ (BaseUCom.proj_conjTranspose m dim false) x]

theorem cEvalMeasPure2g (dim m : Nat) (T E : BaseCom dim)
    (x y : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ + y * yᴴ)
      = c_eval T ((BaseUCom.proj m dim true * x) * (BaseUCom.proj m dim true * x)ᴴ
                  + (BaseUCom.proj m dim true * y) * (BaseUCom.proj m dim true * y)ᴴ)
        + c_eval E ((BaseUCom.proj m dim false * x) * (BaseUCom.proj m dim false * x)ᴴ
                  + (BaseUCom.proj m dim false * y) * (BaseUCom.proj m dim false * y)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul,
    ← outerOfMulg dim _ (BaseUCom.proj_conjTranspose m dim true),
    ← outerOfMulg dim _ (BaseUCom.proj_conjTranspose m dim false)]

/-! ### the block, as a `BaseCom dim` -/

noncomputable def bodyComg (dim an ct ad : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad))
      (Com.useq (Com.embedU (BaseUCom.H ad)) (Com.embedU (BaseUCom.X an))))

noncomputable def blockComg (dim an ct ad r : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H an))
    (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (bodyComg dim an ct ad) Com.cskip))

theorem bodyComg_pure (dim an ct ad : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    c_eval (bodyComg dim an ct ad) (x * xᴴ)
      = (bodyMg dim an ct ad * x) * (bodyMg dim an ct ad * x)ᴴ := by
  have hcz : uc_eval (BaseUCom.CZ ct ad : BaseUCom dim)
      = uc_eval (BaseUCom.H ad : BaseUCom dim) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
          * uc_eval (BaseUCom.H ad : BaseUCom dim) := rfl
  have hb : bodyMg dim an ct ad * x
      = uc_eval (BaseUCom.X an : BaseUCom dim) * (uc_eval (BaseUCom.H ad : BaseUCom dim)
          * (uc_eval (BaseUCom.CNOT ct ad : BaseUCom dim)
              * (uc_eval (BaseUCom.H ad : BaseUCom dim) * x))) := by
    simp only [bodyMg, hcz, Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.X an)) (c_eval (Com.embedU (BaseUCom.H ad))
        (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
          (c_eval (Com.embedU (BaseUCom.H ad)) (x * xᴴ)))) = _
  rw [cEval_embedU_pureg, cEval_embedU_pureg, cEval_embedU_pureg, cEval_embedU_pureg, hb]

/-- ★★★★★★ **THE PER-LEVEL LEMMA, GENERIC IN `dim` AND IN ALL FIVE WIRES.** -/
theorem block_run_g (dim an ct ad tg r : Nat)
    (han : an < dim) (hct : ct < dim) (had : ad < dim) (htg : tg < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) (hrt : r ≠ tg)
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hva : BaseUCom.proj an dim false * v = v)
    (hvr : BaseUCom.proj r dim false * v = v) :
    c_eval (blockComg dim an ct ad r) ((vUg dim an ct ad tg * v) * (vUg dim an ct ad tg * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)
            * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom dim)
              * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v))
            * (uc_eval (BaseUCom.X r : BaseUCom dim)
              * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v))ᴴ) := by
  have hP0 : BaseUCom.proj an dim false
      * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUg dim an ct ad tg * v))
        = SegCohD2Run.hh • (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v) := by
    have h := congrArg (fun M : Square dim => M * v)
      (branch0g dim an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hP1 : BaseUCom.proj an dim true
      * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUg dim an ct ad tg * v))
        = SegCohD2Run.hh • (bodyMg dim an ct ad
            * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)) := by
    have h := congrArg (fun M : Square dim => M * v)
      (branch1g dim an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hQ0 : BaseUCom.proj r dim false * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)
      = uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC3g dim (ct := ct) (tg := tg) (r := r) hct htg hr h5 hrt)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hQ1 : BaseUCom.proj r dim true * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v) = 0 := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC4g dim (ct := ct) (tg := tg) (r := r) hct htg hr h5 hrt)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hR1 : BaseUCom.proj r dim true
      * (uc_eval (BaseUCom.X r : BaseUCom dim)
          * (bodyMg dim an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)))
        = uc_eval (BaseUCom.X r : BaseUCom dim)
            * (bodyMg dim an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)) := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC1g dim (an := an) (ct := ct) (ad := ad) (tg := tg) (r := r)
        han hct had htg hr h1 h5 hrt hra)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hR0 : BaseUCom.proj r dim false
      * (uc_eval (BaseUCom.X r : BaseUCom dim)
          * (bodyMg dim an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v))) = 0 := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC2g dim (an := an) (ct := ct) (ad := ad) (tg := tg) (r := r)
        han hct had htg hr h1 h5 hrt hra)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hbody : bodyMg dim an ct ad
      * (uc_eval (BaseUCom.X r : BaseUCom dim)
          * (bodyMg dim an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)))
        = uc_eval (BaseUCom.X r : BaseUCom dim)
            * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v) := by
    have h := congrArg (fun M : Square dim => M * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v))
      (recC5g dim (an := an) (ct := ct) (ad := ad) (r := r) han hct had hr h1 h2 h3 hra hrc hrd)
    simpa only [Matrix.mul_assoc] using h
  show c_eval (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (bodyComg dim an ct ad) Com.cskip))
      (c_eval (Com.embedU (BaseUCom.H an))
        ((vUg dim an ct ad tg * v) * (vUg dim an ct ad tg * v)ᴴ)) = _
  rw [cEval_embedU_pureg, FormalRV.Framework.BaseCom.c_eval_useq]
  rw [cEvalMeasPure1g dim an, hP0, hP1, cEval_embedU_pureg,
    FormalRV.Framework.BaseCom.c_eval_skip, Matrix.mul_smul]
  rw [cEvalMeasPure2g dim r]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    hR1, hQ1, hR0, hQ0]
  simp only [smul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [FormalRV.Framework.BaseCom.c_eval_skip, bodyComg_pure, Matrix.mul_smul, hbody]
  rw [outerSmulg, outerSmulg, SegCohD2Run.hh_star, SegCohD2Run.hh_sq, add_comm]

#print axioms vUg_basis
#print axioms bodyMg_basis
#print axioms branch0g
#print axioms branch1g
#print axioms recC1g
#print axioms recC2g
#print axioms recC3g
#print axioms recC4g
#print axioms recC5g
#print axioms bodyComg_pure
#print axioms block_run_g

/-! ## §1b commutation of a record-wire `X` with the data gates, generic -/

theorem X_CNOTg (dim w a b : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
      = uc_eval (BaseUCom.CNOT a b : BaseUCom dim) * uc_eval (BaseUCom.X w : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CNOT_proved dim a b f ha hb hab, f_to_vec_X_uc_eval dim w hw,
    f_to_vec_X_uc_eval dim w hw f, f_to_vec_CNOT_proved dim a b _ ha hb hab,
    update_neq _ _ _ _ hwb, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb)]
  exact congrArg _ (update_comm f b w _ _ (Ne.symm hwb))

theorem X_CCXg (dim w a b c : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    uc_eval (BaseUCom.X w : BaseUCom dim) * uc_eval (BaseUCom.CCX a b c : BaseUCom dim)
      = uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * uc_eval (BaseUCom.X w : BaseUCom dim) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CCX dim a b c f ha hb hc hab hac hbc, f_to_vec_X_uc_eval dim w hw,
    f_to_vec_X_uc_eval dim w hw f, f_to_vec_CCX dim a b c _ ha hb hc hab hac hbc,
    update_neq _ _ _ _ hwc, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb),
    update_neq _ _ _ _ (Ne.symm hwc)]
  exact congrArg _ (update_comm f c w _ _ (Ne.symm hwc))

theorem PR_CNOTg (dim w a b : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hwb : w ≠ b) :
    BaseUCom.proj w dim false * uc_eval (BaseUCom.CNOT a b : BaseUCom dim)
      = uc_eval (BaseUCom.CNOT a b : BaseUCom dim) * BaseUCom.proj w dim false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CNOT_proved dim a b f ha hb hab, proj_false_on_f_to_vec dim w hw,
    proj_false_on_f_to_vec dim w hw f, update_neq _ _ _ _ hwb]
  cases hfw : f w with
  | true => simp
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved dim a b f ha hb hab]

theorem PR_CCXg (dim w a b c : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hwc : w ≠ c) :
    BaseUCom.proj w dim false * uc_eval (BaseUCom.CCX a b c : BaseUCom dim)
      = uc_eval (BaseUCom.CCX a b c : BaseUCom dim) * BaseUCom.proj w dim false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CCX dim a b c f ha hb hc hab hac hbc, proj_false_on_f_to_vec dim w hw,
    proj_false_on_f_to_vec dim w hw f, update_neq _ _ _ _ hwc]
  cases hfw : f w with
  | true => simp
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CCX dim a b c f ha hb hc hab hac hbc]

theorem suppPushg (dim w : Nat) (M : Square dim) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hc : BaseUCom.proj w dim false * M = M * BaseUCom.proj w dim false)
    (hv : BaseUCom.proj w dim false * v = v) :
    BaseUCom.proj w dim false * (M * v) = M * v := by
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hv]

theorem xConj_pureVg (dim w : Nat) (y : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ) :
    xConj dim w (y * yᴴ)
      = (uc_eval (BaseUCom.X w : BaseUCom dim) * y)
        * (uc_eval (BaseUCom.X w : BaseUCom dim) * y)ᴴ := by
  rw [uc_eval_X_eq,
    outerOfMulg dim _ (by rw [pad_u_conjTranspose, σx_conjTranspose]) y]
  rfl

/-! ## §2 THE MASK ALGEBRA — `mix`, and covariance of a channel under a record-wire flip -/

noncomputable def mix (dim : Nat) (ws : List Nat) (A : DensityMat dim) : DensityMat dim :=
  branchSum dim (allMasks ws) A

theorem mix_nil (dim : Nat) (A : DensityMat dim) : mix dim [] A = A :=
  branchSum_allMasks_nil dim A

theorem mix_cons (dim w : Nat) (t : List Nat) (A : DensityMat dim) :
    mix dim (w :: t) A = mix dim t A + xConj dim w (mix dim t A) :=
  branchSum_allMasks_cons dim w t A

theorem mix_append (dim : Nat) : ∀ (a b : List Nat) (A : DensityMat dim),
    mix dim (a ++ b) A = mix dim a (mix dim b A)
  | [],     _, _ => by rw [List.nil_append, mix_nil]
  | w :: t, b, A => by
      rw [List.cons_append, mix_cons, mix_cons, mix_append dim t b]

theorem branchSum_addg (dim : Nat) : ∀ (bs : List (List Nat)) (A B : DensityMat dim),
    branchSum dim bs (A + B) = branchSum dim bs A + branchSum dim bs B
  | [],     _, _ => by rw [branchSum_nil, branchSum_nil, branchSum_nil, add_zero]
  | m :: t, A, B => by
      rw [branchSum_cons, branchSum_cons, branchSum_cons, flipBy_add, branchSum_addg dim t]
      abel

theorem branchSum_smulg (dim : Nat) : ∀ (bs : List (List Nat)) (k : ℂ) (A : DensityMat dim),
    branchSum dim bs (k • A) = k • branchSum dim bs A
  | [],     _, _ => by rw [branchSum_nil, branchSum_nil, smul_zero]
  | m :: t, k, A => by
      rw [branchSum_cons, branchSum_cons, flipBy_smul, branchSum_smulg dim t, smul_add]

theorem mix_add (dim : Nat) (ws : List Nat) (A B : DensityMat dim) :
    mix dim ws (A + B) = mix dim ws A + mix dim ws B := branchSum_addg dim _ A B

theorem mix_smul (dim : Nat) (ws : List Nat) (k : ℂ) (A : DensityMat dim) :
    mix dim ws (k • A) = k • mix dim ws A := branchSum_smulg dim _ k A

theorem xConj_comm (dim v w : Nat) (ρ : DensityMat dim) :
    xConj dim v (xConj dim w ρ) = xConj dim w (xConj dim v ρ) := by
  by_cases h : v = w
  · subst h; rfl
  · have hPQ : pad_u dim v σx * pad_u dim w σx = pad_u dim w σx * pad_u dim v σx :=
      pad_u_disjoint_comm' dim v w σx σx h
    show pad_u dim v σx * (pad_u dim w σx * ρ * pad_u dim w σx) * pad_u dim v σx
        = pad_u dim w σx * (pad_u dim v σx * ρ * pad_u dim v σx) * pad_u dim w σx
    have e1 : pad_u dim v σx * (pad_u dim w σx * ρ * pad_u dim w σx) * pad_u dim v σx
        = (pad_u dim v σx * pad_u dim w σx) * ρ * (pad_u dim w σx * pad_u dim v σx) := by
      simp only [Matrix.mul_assoc]
    have e2 : pad_u dim w σx * (pad_u dim v σx * ρ * pad_u dim v σx) * pad_u dim w σx
        = (pad_u dim w σx * pad_u dim v σx) * ρ * (pad_u dim v σx * pad_u dim w σx) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hPQ]

theorem mix_xConj (dim w : Nat) : ∀ (ws : List Nat) (ρ : DensityMat dim),
    mix dim ws (xConj dim w ρ) = xConj dim w (mix dim ws ρ)
  | [],     _ => by rw [mix_nil, mix_nil]
  | v :: t, ρ => by
      rw [mix_cons, mix_cons, xConj_add, mix_xConj dim w t ρ, xConj_comm dim v w]

/-- covariance: the channel `C` does not see an `X` on wire `w`. -/
def XCov (dim w : Nat) (C : BaseCom dim) : Prop :=
  ∀ ρ : DensityMat dim, c_eval C (xConj dim w ρ) = xConj dim w (c_eval C ρ)

theorem sandwich_xConj (dim w : Nat) (M N : Square dim)
    (hM : M * pad_u dim w σx = pad_u dim w σx * M)
    (hN : N * pad_u dim w σx = pad_u dim w σx * N) (ρ : DensityMat dim) :
    M * (xConj dim w ρ) * N = xConj dim w (M * ρ * N) := by
  have e1 : M * (pad_u dim w σx * ρ * pad_u dim w σx) * N
      = (M * pad_u dim w σx) * ρ * (pad_u dim w σx * N) := by simp only [Matrix.mul_assoc]
  have e2 : pad_u dim w σx * (M * ρ * N) * pad_u dim w σx
      = (pad_u dim w σx * M) * ρ * (N * pad_u dim w σx) := by simp only [Matrix.mul_assoc]
  show M * (pad_u dim w σx * ρ * pad_u dim w σx) * N
      = pad_u dim w σx * (M * ρ * N) * pad_u dim w σx
  rw [e1, e2, hM, hN]

theorem conj_xConj (dim w : Nat) (M : Square dim)
    (hM : M * pad_u dim w σx = pad_u dim w σx * M) (ρ : DensityMat dim) :
    M * (xConj dim w ρ) * M = xConj dim w (M * ρ * M) := by
  have e1 : M * (pad_u dim w σx * ρ * pad_u dim w σx) * M
      = (M * pad_u dim w σx) * ρ * (pad_u dim w σx * M) := by simp only [Matrix.mul_assoc]
  have e2 : pad_u dim w σx * (M * ρ * M) * pad_u dim w σx
      = (pad_u dim w σx * M) * ρ * (M * pad_u dim w σx) := by simp only [Matrix.mul_assoc]
  show M * (pad_u dim w σx * ρ * pad_u dim w σx) * M
      = pad_u dim w σx * (M * ρ * M) * pad_u dim w σx
  rw [e1, e2, hM]

theorem XCov_skip (dim w : Nat) : XCov dim w (Com.cskip : BaseCom dim) := fun ρ => by
  rw [FormalRV.Framework.BaseCom.c_eval_skip, FormalRV.Framework.BaseCom.c_eval_skip]

theorem XCov_useq (dim w : Nat) (C1 C2 : BaseCom dim) (h1 : XCov dim w C1) (h2 : XCov dim w C2) :
    XCov dim w (Com.useq C1 C2) := fun ρ => by
  rw [FormalRV.Framework.BaseCom.c_eval_useq, h1, h2,
    FormalRV.Framework.BaseCom.c_eval_useq]

theorem XCov_embedU (dim w : Nat) (U : BaseUCom dim)
    (hU : uc_eval U * pad_u dim w σx = pad_u dim w σx * uc_eval U) :
    XCov dim w (Com.embedU U) := fun ρ => by
  have hU' : (uc_eval U)ᴴ * pad_u dim w σx = pad_u dim w σx * (uc_eval U)ᴴ := by
    have h := congrArg (fun M : Square dim => Mᴴ) hU
    simp only [Matrix.conjTranspose_mul, pad_u_conjTranspose, σx_conjTranspose] at h
    exact h.symm
  show uc_eval U * (xConj dim w ρ) * (uc_eval U)ᴴ = xConj dim w (uc_eval U * ρ * (uc_eval U)ᴴ)
  exact sandwich_xConj dim w _ _ hU hU' ρ

theorem XCov_meas (dim w m : Nat) (T E : BaseCom dim) (hwm : w ≠ m)
    (hT : XCov dim w T) (hE : XCov dim w E) :
    XCov dim w (Com.meas m T E) := fun ρ => by
  have hcomm : ∀ b : Bool, BaseUCom.proj m dim b * pad_u dim w σx
      = pad_u dim w σx * BaseUCom.proj m dim b := by
    intro b
    rw [proj_eq_pad]
    exact pad_u_disjoint_comm' dim m w _ σx (Ne.symm hwm)
  rw [FormalRV.Framework.BaseCom.c_eval_meas, FormalRV.Framework.BaseCom.c_eval_meas,
    BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  rw [conj_xConj dim w _ (hcomm true), conj_xConj dim w _ (hcomm false), hT, hE, xConj_add]

theorem cEval_mix (dim : Nat) (C : BaseCom dim) : ∀ (ws : List Nat) (A B : DensityMat dim),
    (∀ w ∈ ws, XCov dim w C) → c_eval C A = B → c_eval C (mix dim ws A) = mix dim ws B
  | [],     A, B, _, hA => by rw [mix_nil, mix_nil, hA]
  | w :: t, A, B, h, hA => by
      rw [mix_cons, mix_cons, FormalRV.Framework.BaseCom.c_eval_add,
        h w (by simp) (mix dim t A),
        cEval_mix dim C t A B (fun u hu => h u (by simp [hu])) hA]

/-! ### the gate-level covariance facts -/

theorem uc_eval_app1_comm (dim q w : Nat) (U : BaseUnitary 1) (hqw : q ≠ w)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (UCom.app1 U q : BaseUCom dim) * pad_u dim w B
      = pad_u dim w B * uc_eval (UCom.app1 U q : BaseUCom dim) := by
  cases U with
  | R θ φ lam => exact pad_u_disjoint_comm' dim q w (rotation θ φ lam) B hqw

theorem XCov_H (dim w q : Nat) (h : w ≠ q) : XCov dim w (Com.embedU (BaseUCom.H q)) :=
  XCov_embedU dim w _ (uc_eval_app1_comm dim q w BaseUCom.U_H (Ne.symm h) σx)

theorem XCov_X (dim w q : Nat) (h : w ≠ q) : XCov dim w (Com.embedU (BaseUCom.X q)) :=
  XCov_embedU dim w _ (uc_eval_app1_comm dim q w BaseUCom.U_X (Ne.symm h) σx)

theorem XCov_CNOT (dim w a b : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    XCov dim w (Com.embedU (BaseUCom.CNOT a b : BaseUCom dim)) := by
  refine XCov_embedU dim w _ ?_
  rw [← uc_eval_X_eq]
  exact (X_CNOTg dim w a b hw ha hb hab hwa hwb).symm

theorem XCov_CCX (dim w a b c : Nat) (hw : w < dim) (ha : a < dim) (hb : b < dim) (hc : c < dim)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    XCov dim w (Com.embedU (BaseUCom.CCX a b c : BaseUCom dim)) := by
  refine XCov_embedU dim w _ ?_
  rw [← uc_eval_X_eq]
  exact (X_CCXg dim w a b c hw ha hb hc hab hac hbc hwa hwb hwc).symm

theorem XCov_blockComg (dim an ct ad r w : Nat)
    (hw : w < dim) (hct : ct < dim) (had : ad < dim)
    (hcd : ct ≠ ad)
    (h1 : w ≠ an) (h2 : w ≠ ct) (h3 : w ≠ ad) (h4 : w ≠ r) :
    XCov dim w (blockComg dim an ct ad r) := by
  refine XCov_useq dim w _ _ (XCov_H dim w an h1) ?_
  refine XCov_useq dim w _ _ (XCov_meas dim w an _ _ h1 (XCov_X dim w r h4) (XCov_skip dim w)) ?_
  refine XCov_meas dim w r _ _ h4 ?_ (XCov_skip dim w)
  refine XCov_useq dim w _ _ (XCov_H dim w ad h3) ?_
  refine XCov_useq dim w _ _ (XCov_CNOT dim w ct ad hw hct had hcd h2 h3) ?_
  exact XCov_useq dim w _ _ (XCov_H dim w ad h3) (XCov_X dim w an h1)

#print axioms X_CNOTg
#print axioms X_CCXg
#print axioms PR_CNOTg
#print axioms PR_CCXg
#print axioms xConj_pureVg
#print axioms mix_append
#print axioms mix_add
#print axioms mix_smul
#print axioms mix_xConj
#print axioms cEval_mix
#print axioms XCov_blockComg

/-! ## §3 THE DEPTH RECURSION -/

/-- the record band of a depth-`d` instance based at `cb`: `2^d - 1` wires, `[cb, cb+2^d-2]`.
    Written RECURSIVELY, exactly as the two recursive calls and the level's own `measure`
    partition it. -/
def recBand : Nat → Nat → List Nat
  | _,  0     => []
  | cb, d + 1 => recBand cb d ++ recBand (cb + 2 ^ d - 1) d ++ [cb + 2 ^ (d + 1) - 2]

theorem recBand_zero (cb : Nat) : recBand cb 0 = [] := rfl

theorem recBand_succ (cb d : Nat) :
    recBand cb (d + 1)
      = recBand cb d ++ recBand (cb + 2 ^ d - 1) d ++ [cb + 2 ^ (d + 1) - 2] := rfl

theorem recBand_bounds (cb : Nat) : ∀ (d w : Nat), w ∈ recBand cb d → cb ≤ w ∧ w + 2 ≤ cb + 2 ^ d
  | 0,     w, hw => absurd hw (by rw [recBand_zero]; simp)
  | d + 1, w, hw => by
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [recBand_succ] at hw
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h1 | h2
        · have := recBand_bounds cb d w h1; omega
        · have := recBand_bounds (cb + 2 ^ d - 1) d w h2; omega
      · have hx := List.mem_singleton.mp h
        subst hx
        omega

/-- ★★★★★★ **THE DEPTH-`d` CHANNEL.**  `d = 0` is the leaf (the net data unitary, one `CX`);
    `d+1` is the paper's recursion: `CCX ; SEG(d) ; CX ; SEG(d) ; CX ; measure-uncompute`. -/
noncomputable def segChan (dim addrB ancB tg : Nat) : Nat → Nat → Nat → BaseCom dim
  | 0,     ct, _  => Com.embedU (BaseUCom.CNOT ct tg)
  | d + 1, ct, cb =>
      Com.useq (Com.embedU (BaseUCom.CCX ct (addrB + d) (ancB + d)))
        (Com.useq (segChan dim addrB ancB tg d (ancB + d) cb)
          (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
            (Com.useq (segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1))
              (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
                (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2))))))

theorem segChan_zero (dim addrB ancB tg ct cb : Nat) :
    segChan dim addrB ancB tg 0 ct cb = Com.embedU (BaseUCom.CNOT ct tg) := rfl

theorem segChan_succ (dim addrB ancB tg : Nat) (d ct cb : Nat) :
    segChan dim addrB ancB tg (d + 1) ct cb
      = Com.useq (Com.embedU (BaseUCom.CCX ct (addrB + d) (ancB + d)))
          (Com.useq (segChan dim addrB ancB tg d (ancB + d) cb)
            (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
              (Com.useq (segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1))
                (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
                  (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2)))))) := rfl

/-- ★★★★★ **A RECORD WIRE OF ANOTHER SUB-BLOCK IS INVISIBLE TO THIS ONE** — by induction on the
    depth, so it holds at every level of the recursion. -/
theorem XCov_segChan (dim addrB ancB tg : Nat) (d : Nat) :
    ∀ (ct cb w : Nat),
      addrB + d ≤ ancB → ancB + d ≤ tg → tg < dim → ancB + d ≤ ct → ct ≠ tg → ct < dim →
      tg < cb → ct < cb → cb + 2 ^ d ≤ dim + 1 →
      w < dim → tg < w → ct < w → w ∉ recBand cb d →
      XCov dim w (segChan dim addrB ancB tg d ct cb) := by
  induction d with
  | zero =>
      intro ct cb w _ _ htg _ hcne hct _ _ _ hw htw hcw _
      rw [segChan_zero]
      exact XCov_CNOT dim w ct tg hw hct htg hcne (by omega) (by omega)
  | succ d ih =>
      intro ct cb w hA hB htg hC hcne hct hRt hRc hRd hw htw hcw hnr
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hanlt : ancB + d < dim := by omega
      have hadlt : addrB + d < dim := by omega
      have hn1 : w ∉ recBand cb d := by
        intro hmem
        refine hnr ?_
        rw [recBand_succ]
        exact List.mem_append_left _ (List.mem_append_left _ hmem)
      have hn2 : w ∉ recBand (cb + 2 ^ d - 1) d := by
        intro hmem
        refine hnr ?_
        rw [recBand_succ]
        exact List.mem_append_left _ (List.mem_append_right _ hmem)
      have hnr2 : w ≠ cb + 2 ^ (d + 1) - 2 := by
        intro heq
        refine hnr ?_
        rw [recBand_succ, heq]
        exact List.mem_append_right _ (by simp)
      rw [segChan_succ]
      refine XCov_useq dim w _ _
        (XCov_CCX dim w ct (addrB + d) (ancB + d) hw hct hadlt hanlt
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
      refine XCov_useq dim w _ _
        (ih (ancB + d) cb w (by omega) (by omega) htg (by omega) (by omega) hanlt
          (by omega) (by omega) (by omega) hw htw (by omega) hn1) ?_
      refine XCov_useq dim w _ _
        (XCov_CNOT dim w ct (ancB + d) hw hct hanlt (by omega) (by omega) (by omega)) ?_
      refine XCov_useq dim w _ _
        (ih (ancB + d) (cb + 2 ^ d - 1) w (by omega) (by omega) htg (by omega) (by omega) hanlt
          (by omega) (by omega) (by omega) hw htw (by omega) hn2) ?_
      refine XCov_useq dim w _ _
        (XCov_CNOT dim w ct (ancB + d) hw hct hanlt (by omega) (by omega) (by omega)) ?_
      exact XCov_blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2) w
        hw hct hadlt (by omega) (by omega) (by omega) (by omega) hnr2

/-! ### ★★★★★★★ THE INDUCTION ON THE RECURSION DEPTH -/

theorem segChan_run (dim addrB ancB tg : Nat) (d : Nat) :
    ∀ (ct cb : Nat) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      addrB + d ≤ ancB → ancB + d ≤ tg → tg < dim → ancB + d ≤ ct → ct ≠ tg → ct < dim →
      tg < cb → ct < cb → cb + 2 ^ d ≤ dim + 1 →
      (∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v) →
      (∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) →
      c_eval (segChan dim addrB ancB tg d ct cb) (v * vᴴ)
        = mix dim (recBand cb d)
            (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • ((uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)
                * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)ᴴ)) := by
  induction d with
  | zero =>
      intro ct cb v _ _ _ _ _ _ _ _ _ _ _
      rw [segChan_zero, cEval_embedU_pureg, recBand_zero, mix_nil]
      norm_num
  | succ d ih =>
      intro ct cb v hA hB htg hC hcne hct hRt hRc hRd hanc hrec
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hanlt : ancB + d < dim := by omega
      have hadlt : addrB + d < dim := by omega
      have hrrlt : cb + 2 ^ (d + 1) - 2 < dim := by omega
      have hmem1 : ∀ x ∈ recBand cb d, x ∈ recBand cb (d + 1) := by
        intro x hx; rw [recBand_succ]
        exact List.mem_append_left _ (List.mem_append_left _ hx)
      have hmem2 : ∀ x ∈ recBand (cb + 2 ^ d - 1) d, x ∈ recBand cb (d + 1) := by
        intro x hx; rw [recBand_succ]
        exact List.mem_append_left _ (List.mem_append_right _ hx)
      have hmemr : (cb + 2 ^ (d + 1) - 2) ∈ recBand cb (d + 1) := by
        rw [recBand_succ]; exact List.mem_append_right _ (by simp)
      -- the five intermediate vectors
      obtain ⟨v1, hv1⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CCX ct (addrB + d) (ancB + d) : BaseUCom dim) * v := ⟨_, rfl⟩
      obtain ⟨v2, hv2⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT (ancB + d) tg : BaseUCom dim) * v1 := ⟨_, rfl⟩
      obtain ⟨v3, hv3⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim) * v2 := ⟨_, rfl⟩
      obtain ⟨v4, hv4⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT (ancB + d) tg : BaseUCom dim) * v3 := ⟨_, rfl⟩
      obtain ⟨v5, hv5⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim) * v4 := ⟨_, rfl⟩
      have hv5eq : v5 = vUg dim (ancB + d) ct (addrB + d) tg * v := by
        rw [hv5, hv4, hv3, hv2, hv1, vUg]
        simp only [Matrix.mul_assoc]
      -- cleanliness propagates through the unitary prefix
      have hv1anc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v1 = v1 := by
        intro j hj
        rw [hv1]
        refine suppPushg dim _ _ _ ?_ (hanc j (by omega))
        exact PR_CCXg dim (ancB + j) ct (addrB + d) (ancB + d)
          (by omega) hct hadlt hanlt (by omega) (by omega) (by omega) (by omega)
      have hv1rec : ∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v1 = v1 := by
        intro r hr
        have hrb := recBand_bounds cb d r hr
        rw [hv1]
        refine suppPushg dim _ _ _ ?_ (hrec r (hmem1 r hr))
        exact PR_CCXg dim r ct (addrB + d) (ancB + d)
          (by omega) hct hadlt hanlt (by omega) (by omega) (by omega) (by omega)
      have hIH1 := ih (ancB + d) cb v1 (by omega) (by omega) htg (by omega) (by omega) hanlt
        (by omega) (by omega) (by omega) hv1anc hv1rec
      rw [← hv2] at hIH1
      have hv3anc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v3 = v3 := by
        intro j hj
        rw [hv3]
        refine suppPushg dim _ _ _
          (PR_CNOTg dim (ancB + j) ct (ancB + d) (by omega) hct hanlt (by omega) (by omega)) ?_
        rw [hv2]
        refine suppPushg dim _ _ _
          (PR_CNOTg dim (ancB + j) (ancB + d) tg (by omega) hanlt htg (by omega) (by omega)) ?_
        exact hv1anc j hj
      have hv3rec : ∀ r ∈ recBand (cb + 2 ^ d - 1) d,
          BaseUCom.proj r dim false * v3 = v3 := by
        intro r hr
        have hrb := recBand_bounds (cb + 2 ^ d - 1) d r hr
        rw [hv3]
        refine suppPushg dim _ _ _
          (PR_CNOTg dim r ct (ancB + d) (by omega) hct hanlt (by omega) (by omega)) ?_
        rw [hv2]
        refine suppPushg dim _ _ _
          (PR_CNOTg dim r (ancB + d) tg (by omega) hanlt htg (by omega) (by omega)) ?_
        rw [hv1]
        refine suppPushg dim _ _ _ ?_ (hrec r (hmem2 r hr))
        exact PR_CCXg dim r ct (addrB + d) (ancB + d)
          (by omega) hct hadlt hanlt (by omega) (by omega) (by omega) (by omega)
      have hIH2 := ih (ancB + d) (cb + 2 ^ d - 1) v3 (by omega) (by omega) htg (by omega)
        (by omega) hanlt (by omega) (by omega) (by omega) hv3anc hv3rec
      rw [← hv4] at hIH2
      -- covariance of the tail under a flip on either sub-band
      have hcov1 : ∀ w ∈ recBand cb d,
          XCov dim w (Com.embedU (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim)) := by
        intro w hw
        have hrb := recBand_bounds cb d w hw
        exact XCov_CNOT dim w ct (ancB + d) (by omega) hct hanlt
          (by omega) (by omega) (by omega)
      have hcov3 : ∀ w ∈ recBand (cb + 2 ^ d - 1) d,
          XCov dim w (Com.embedU (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim)) := by
        intro w hw
        have hrb := recBand_bounds (cb + 2 ^ d - 1) d w hw
        exact XCov_CNOT dim w ct (ancB + d) (by omega) hct hanlt
          (by omega) (by omega) (by omega)
      have hcov2 : ∀ w ∈ recBand cb d,
          XCov dim w (segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1)) := by
        intro w hw
        have hrb := recBand_bounds cb d w hw
        refine XCov_segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1) w
          (by omega) (by omega) htg (by omega) (by omega) hanlt (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) ?_
        intro hmem
        have := recBand_bounds (cb + 2 ^ d - 1) d w hmem
        omega
      have hcovB1 : ∀ w ∈ recBand cb d,
          XCov dim w (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2)) := by
        intro w hw
        have hrb := recBand_bounds cb d w hw
        exact XCov_blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2) w
          (by omega) hct hadlt (by omega) (by omega) (by omega) (by omega) (by omega)
      have hcovB2 : ∀ w ∈ recBand (cb + 2 ^ d - 1) d,
          XCov dim w (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2)) := by
        intro w hw
        have hrb := recBand_bounds (cb + 2 ^ d - 1) d w hw
        exact XCov_blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2) w
          (by omega) hct hadlt (by omega) (by omega) (by omega) (by omega) (by omega)
      -- the level's own measure-uncompute block
      have hblock := block_run_g dim (ancB + d) ct (addrB + d) tg (cb + 2 ^ (d + 1) - 2)
        hanlt hct hadlt htg hrrlt
        (by omega) (by omega) (by omega) (by omega) hcne (by omega)
        (by omega) (by omega) (by omega) (by omega)
        v (hanc d (by omega)) (hrec _ hmemr)
      -- the four push-through steps
      have hs2 : c_eval (Com.embedU (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim))
            (mix dim (recBand cb d) (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • (v2 * v2ᴴ)))
          = mix dim (recBand cb d) (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • (v3 * v3ᴴ)) := by
        refine cEval_mix dim _ _ _ _ hcov1 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, cEval_embedU_pureg, ← hv3]
      have hs3 : c_eval (segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1))
            (mix dim (recBand cb d) (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • (v3 * v3ᴴ)))
          = mix dim (recBand cb d) (mix dim (recBand (cb + 2 ^ d - 1) d)
              ((((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹) • (v4 * v4ᴴ))) := by
        refine cEval_mix dim _ _ _ _ hcov2 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, hIH2, ← mix_smul, smul_smul]
      have hs4 : c_eval (Com.embedU (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim))
            (mix dim (recBand cb d) (mix dim (recBand (cb + 2 ^ d - 1) d)
              ((((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹) • (v4 * v4ᴴ))))
          = mix dim (recBand cb d) (mix dim (recBand (cb + 2 ^ d - 1) d)
              ((((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹) • (v5 * v5ᴴ))) := by
        refine cEval_mix dim _ _ _ _ hcov1 ?_
        refine cEval_mix dim _ _ _ _ hcov3 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, cEval_embedU_pureg, ← hv5]
      have hs5 : c_eval (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2))
            (mix dim (recBand cb d) (mix dim (recBand (cb + 2 ^ d - 1) d)
              ((((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹) • (v5 * v5ᴴ))))
          = mix dim (recBand cb d) (mix dim (recBand (cb + 2 ^ d - 1) d)
              (mix dim [cb + 2 ^ (d + 1) - 2]
                ((((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * (2 : ℂ)⁻¹)
                  • ((uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)
                      * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)ᴴ)))) := by
        refine cEval_mix dim _ _ _ _ hcovB1 ?_
        refine cEval_mix dim _ _ _ _ hcovB2 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, hv5eq, hblock,
          mix_cons, mix_nil, xConj_smul, xConj_pureVg, smul_add, smul_smul, smul_smul]
      have hK : ((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * (2 : ℂ)⁻¹
          = ((2 : ℂ) ^ (2 ^ (d + 1) - 1))⁻¹ := by
        have hn : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + (2 ^ d - 1) + 1 := by omega
        rw [hn, pow_succ, pow_add, mul_inv, mul_inv]
      rw [segChan_succ]
      simp only [FormalRV.Framework.BaseCom.c_eval_useq]
      rw [cEval_embedU_pureg, ← hv1, hIH1, hs2, hs3, hs4, hs5, hK,
        recBand_succ, mix_append, mix_append]

theorem recBand_length : ∀ (cb d : Nat), (recBand cb d).length = 2 ^ d - 1
  | _,  0     => rfl
  | cb, d + 1 => by
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      rw [recBand_succ, List.length_append, List.length_append,
        recBand_length cb d, recBand_length (cb + 2 ^ d - 1) d]
      simp only [List.length_cons, List.length_nil]
      omega

#print axioms recBand_bounds
#print axioms recBand_length
#print axioms XCov_segChan
#print axioms segChan_run

/-! ## §4 ★★★★★★ THE CONTROL — AT THE `d = 2` POINT `segChan` **IS** THE REAL LOWERING

⚠ `segChan` would be worthless if it were a lookalike.  §4a shows the generic channel
INSTANTIATES to `lkSegC` (`SegCohD2.lkSegC`, the `Option.get` of the actual
`elabAt … |>.toBaseCom`), as a channel; §4b then REPROVES `SegCohD2Run.seg_run`'s equation and
§4c the whole row `unaryQROMSegCoh_row_at_d2` from `segChan_run` alone. -/

theorem recBand_7_2 : recBand 7 2 = [7, 8, 9] := rfl

theorem segChan_d2_unfold :
    segChan 10 0 2 4 2 6 7
      = Com.useq (Com.embedU (BaseUCom.CCX 6 1 3))
          (Com.useq (segChan 10 0 2 4 1 3 7)
            (Com.useq (Com.embedU (BaseUCom.CNOT 6 3))
              (Com.useq (segChan 10 0 2 4 1 3 8)
                (Com.useq (Com.embedU (BaseUCom.CNOT 6 3))
                  (blockComg 10 3 6 1 9))))) := rfl

theorem segChan_d1_at7 :
    segChan 10 0 2 4 1 3 7
      = Com.useq (Com.embedU (BaseUCom.CCX 3 0 2))
          (Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 2))
              (Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
                (Com.useq (Com.embedU (BaseUCom.CNOT 3 2))
                  (blockComg 10 2 3 0 7))))) := rfl

theorem segChan_d1_at8 :
    segChan 10 0 2 4 1 3 8
      = Com.useq (Com.embedU (BaseUCom.CCX 3 0 2))
          (Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
            (Com.useq (Com.embedU (BaseUCom.CNOT 3 2))
              (Com.useq (Com.embedU (BaseUCom.CNOT 2 4))
                (Com.useq (Com.embedU (BaseUCom.CNOT 3 2))
                  (blockComg 10 2 3 0 8))))) := rfl

/-- ★★★★★★ **§4a THE GENERIC CHANNEL IS THE REAL `d = 2` LOWERING.**  `segChan` differs from
    `SegCohD2Run.segCom` only by the `Com.cskip`s the `for`-loop leaves where `T`'s bit is `0`;
    as channels they are equal. -/
theorem segChan_c_eval_eq_lkSegC (ρ : DensityMat 10) :
    c_eval (segChan 10 0 2 4 2 6 7) ρ = c_eval SegCohD2.lkSegC ρ := by
  rw [SegCohD2Run.segCom_pin, segChan_d2_unfold, segChan_d1_at7, segChan_d1_at8]
  simp only [SegCohD2Run.segCom, SegCohD2Run.innerCom, SegCohD2Run.blockCom, SegCohD2Run.bodyCom,
    blockComg, bodyComg, FormalRV.Framework.BaseCom.c_eval_useq,
    FormalRV.Framework.BaseCom.c_eval_skip]
  -- the ONLY residual difference is `Gate.toUCom 10 (Gate.CCX a b c)` vs `BaseUCom.CCX a b c`
  rfl

/-- **§4b `SegCohD2Run.seg_run`, REPROVED FROM THE GENERIC INDUCTION.** -/
theorem seg_run_of_generic (v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ)
    (hv2 : BaseUCom.proj 2 10 false * v = v) (hv3 : BaseUCom.proj 3 10 false * v = v)
    (hv7 : BaseUCom.proj 7 10 false * v = v) (hv8 : BaseUCom.proj 8 10 false * v = v)
    (hv9 : BaseUCom.proj 9 10 false * v = v) :
    c_eval SegCohD2.lkSegC (v * vᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • ((uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v)
              * (uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v)ᴴ)) := by
  rw [← segChan_c_eval_eq_lkSegC]
  rw [segChan_run 10 0 2 4 2 6 7 v (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j hj
        interval_cases j
        · exact hv2
        · exact hv3)
    (by intro r hr
        have hr' : r = 7 ∨ r = 8 ∨ r = 9 := by
          rw [recBand_7_2] at hr; simpa using hr
        rcases hr' with rfl | rfl | rfl
        · exact hv7
        · exact hv8
        · exact hv9)]
  rw [recBand_7_2, show ((2 : ℂ) ^ (2 ^ 2 - 1))⁻¹ = (8 : ℂ)⁻¹ from by norm_num]
  rfl

/-- **§4c AND THE WHOLE `d = 2` ROW, FROM `segChan_run` ALONE.**  Identical statement to
    `SegCohD2Run.unaryQROMSegCoh_row_at_d2`; the circuit half now comes from the generic
    depth induction rather than from the hand-run `seg_run`.
    ⚠ STILL `_row_at_d2`: `ctx2` pins `d = 2` on the SPEC side. -/
theorem unaryQROMSegCoh_row_at_d2_via_segChan_run :
    specTriple lkSegReq lkDefs 64 ctx2 10 SegCohD2.lkSegC := by
  refine SegCohD2.lkSeg_row_at_d2_of_residual ?_
  show ∀ jy < 4, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval SegCohD2.lkSegC (inVec jy ju g * (inVec jy ju g)ᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • (outVec jy ju g * (outVec jy ju g)ᴴ))
  intro jy hjy ju hju g
  rw [seg_run_of_generic (inVec jy ju g)
      (SegCohD2Run.inVec_supp jy ju g 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (SegCohD2Run.inVec_supp jy ju g 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (SegCohD2Run.inVec_supp jy ju g 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (SegCohD2Run.inVec_supp jy ju g 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (SegCohD2Run.inVec_supp jy ju g 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)),
    SegCohD2Run.outVec_is_cnot jy ju hjy hju g]

#print axioms segChan_c_eval_eq_lkSegC
#print axioms seg_run_of_generic
#print axioms unaryQROMSegCoh_row_at_d2_via_segChan_run

/-- ★ **THE WHOLE HYPOTHESIS BUNDLE OF `segChan_run` HAS A MODEL** — a concrete `(dim, layout, d,
    v)` satisfying EVERY conjunct, with `v * vᴴ ≠ 0` so the conclusion is not about the zero
    channel.  (`unaryQROMSegCoh_row_at_d2_via_segChan_run` is the stronger witness: it satisfies
    the same bundle at the REAL `inVec`.) -/
theorem segChan_run_hypotheses_are_satisfiable :
    ∃ (dim addrB ancB tg d ct cb : Nat) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      (addrB + d ≤ ancB ∧ ancB + d ≤ tg ∧ tg < dim ∧ ancB + d ≤ ct ∧ ct ≠ tg ∧ ct < dim ∧
        tg < cb ∧ ct < cb ∧ cb + 2 ^ d ≤ dim + 1)
      ∧ (∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v)
      ∧ (∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v)
      ∧ v * vᴴ ≠ 0 := by
  refine ⟨10, 0, 2, 4, 2, 6, 7, f_to_vec 10 (fun _ => false), ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · intro j hj
    interval_cases j <;>
      · rw [proj_false_on_f_to_vec 10 _ (by norm_num)]
        simp
  · intro r hr
    rw [recBand_7_2] at hr
    have hr' : r = 7 ∨ r = 8 ∨ r = 9 := by simpa using hr
    rcases hr' with rfl | rfl | rfl <;>
      · rw [proj_false_on_f_to_vec 10 _ (by norm_num)]
        simp
  · exact FormalRV.Shor.ProgramAdapters.CircPairRail.outerOf_self_ne_zero 10 (fun _ => false)

/-! ## §5 ⚠ WHAT IS AND IS NOT GENERIC — the residual, stated as `Prop`s

`segChan_run` is generic in `d`, `dim`, `addrB`, `ancB`, `tg`, `ct` and `cb`.  **It is not the
row.**  Two things stand between it and a `unaryQROMSegCoh_correct`, and a THIRD is not a gap but
a restriction.

⚠⚠⚠ **THE RESTRICTION: `T ≡ 1` IS LOAD-BEARING, AND IT IS WHY "the outer and inner levels are the
same lemma".**  `aenvT` and `ctx2.arrs` both fix the table to the constant `1`.  One level's two
recursive calls differ ONLY in their `base` argument, so at a CONSTANT table they elaborate to the
SAME gate sequence and the net data unitary is a single `CX(ct, posBase)` at EVERY depth — which
is exactly what `segChan`'s `d = 0` leaf is and what `vUg`'s five-gate shape needs.  At a
non-constant table the two sub-calls implement DIFFERENT unitaries, the leaf is a FOLD of `CX`s
(one per set bit of `T[tOff+base]`), and `branch0g`'s `CX(ct,tg)` conclusion is replaced by the
address-dependent QROM.  §5c pins this on the real parse. -/

/-- ⚠ **RESIDUAL 1 — THE ELABORATOR AT A SYMBOLIC `d`.**  `SegCohD2.lkSegC` is the `Option.get` of
    `elabAt … 19 env2 lkSegBody |>.toBaseCom aenvT 10 env2 0`, every index a numeral.  Stated up to
    CHANNEL equality because the `for`-loop leaves `Com.cskip`s where `T`'s bit is `0`, so the
    lowering is never syntactically `segChan`.  The `d`-indexed fuel is measured:
    `ListDriverLane.lkSeg_ground_fuel` gives `13 / 19 / 25` at `d = 1 / 2 / 3`, i.e. `6*d + 7`. -/
def segChan_is_the_lowering (dim addrB ancB tg d ct cb : Nat) (env : VarEnv) : Prop :=
  ∃ C : BaseCom dim,
    (elabAt lkGadgets aenvT (6 * d + 7) env lkSegBody).toBaseCom aenvT dim env 0 = some C
      ∧ ∀ ρ : DensityMat dim, c_eval C ρ = c_eval (segChan dim addrB ancB tg d ct cb) ρ

/-- ✅ …and RESIDUAL 1 IS SATISFIABLE — it holds at the one point where both sides are numerals,
    against the REAL lowering.  So `segChan` is not a lookalike: at `d = 2` it IS the channel the
    elaborator produces. -/
theorem segChan_is_the_lowering_at_d2 : segChan_is_the_lowering 10 0 2 4 2 6 7 env2 :=
  ⟨SegCohD2.lkSegC, SegCohD2.lkSegC_is_the_lowering, fun ρ => (segChan_c_eval_eq_lkSegC ρ).symm⟩

/-- ⚠ **RESIDUAL 2 — THE SPEC SIDE AT A SYMBOLIC `d`.**  Both conjuncts are `decide`/`interval_cases`
    facts at `d = 2`, `W = 2`, `dim = 10` today (`lkSeg_restWires_at_d2`, `outVec_is_cnot`).  ⚠ the
    second conjunct is `T ≡ 1`-specific: at a general table the `ensures` is not a single `CX`
    applied to the `assumes`.  ⚠ `W` cannot be left free either — `xorLow` is a RECURSIVE `define`
    and `SExpr.evalF` is fuel-bounded, so any generic statement must bound `W` by the fuel. -/
def lkSeg_spec_side_generic (c : Ctx) (dim cb d ct tg : Nat) : Prop :=
  restWires dim (Ket.wires lkDefs 64 c lkSegKet) = recBand cb d
    ∧ Ket.toVec lkDefs 64 c dim lkSegKet
        = uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim)
            * Assertion.toVec lkDefs 64 c dim lkSegPre

/-- ✅ …and RESIDUAL 2 IS SATISFIABLE at the `d = 2` point, at every instance of the block's own
    `∀ y < 2^W . ∀ u < 2 . ∀α` prefix.  So neither residual hides an unsatisfiable side condition. -/
theorem lkSeg_spec_side_generic_at_d2 (jy ju : Nat) (hjy : jy < 4) (hju : ju < 2) (g : ℕ → ℂ) :
    lkSeg_spec_side_generic (ctxAt jy ju g) 10 7 2 6 4 := by
  refine ⟨?_, ?_⟩
  · rw [lkSeg_restWires_at_d2 jy ju g, recBand_7_2]
  · exact SegCohD2Run.outVec_is_cnot jy ju hjy hju g

/-! ### §5c ⚠⚠ THE `T ≡ 1` RESTRICTION, PINNED ON THE REAL PARSE -/

/-- every `CX`'s (control, target) pair that is already a literal, in source order. -/
def cxLits : Circ → List (Nat × Nat)
  | .CX (.lit a) (.lit b)                                        => [(a, b)]
  | .seq a b | .ite _ a b                                        => cxLits a ++ cxLits b
  | .cif _ b | .embed _ b | .ctrl _ b | .cifPar _ _ _ _ b       => cxLits b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => cxLits b
  | _                                                            => []

/-- a table that is NOT constant and still satisfies the block's `∀ k < 2^d . T[…] < 2^W`
    (`W = 2`, so `1` and `2` are both admissible). -/
def aenvT2 : ArrEnv := [("T", fun k => if k = 0 then 1 else 2)]

/-- ⚠⚠⚠ **THE FOUR LEAVES OF A DEPTH-2 INSTANCE ARE NOT THE SAME CIRCUIT AT A NON-CONSTANT
    TABLE.**  At `T ≡ 1` every leaf is `CX(·, 4)`; at `aenvT2` the leaves at `base = 1,2,3` are
    `CX(·, 5)`.  This is the exact reason `segChan`'s single-`CX` leaf — and with it
    `SegCohD2Run.inner_run`'s "the net data unitary is `CX(3,4)`" — is a `T ≡ 1` statement. -/
theorem lkSeg_leaves_differ_at_a_nonconstant_table :
    cxLits (elabAt lkGadgets aenvT 19 env2 lkSegBody)
      ≠ cxLits (elabAt lkGadgets aenvT2 19 env2 lkSegBody) := by decide

#print axioms segChan_run_hypotheses_are_satisfiable
#print axioms segChan_is_the_lowering_at_d2
#print axioms lkSeg_spec_side_generic_at_d2
#print axioms lkSeg_leaves_differ_at_a_nonconstant_table

end FormalRV.Examples.Lookup.SegCohGeneric
