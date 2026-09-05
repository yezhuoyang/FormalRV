/-
  **`lkSegResidual` IS DISCHARGED — `unaryQROMSegCoh`'s obligation HOLDS at d = 2, on the REAL
  lowering, with NO hypotheses.**

  `unaryQROMSegCoh_row_at_d2 : specTriple lkSegReq lkDefs 64 ctx2 10 lkSegC` is a closed `Prop`:
  no arguments, no side conditions, `lkSegResidual_holds` fully proved. `lkSegC` is the actual
  `elabAt … |>.toBaseCom` term (`SegCohD2.lkSegC_is_the_lowering`), not a `∀ C`.

  ⚠⚠ **IT IS DELIBERATELY *NOT* NAMED `unaryQROMSegCoh_correct`, AND THAT IS NOT MODESTY.**
  `ctx2` pins `d = 2` and `dim = 10`. **Every other `<block>_correct` in this corpus is GENERIC** —
  universally quantified over `c : Ctx`, `dim` and the block's parameters (`mcz_correct`,
  `gidneyInterior_correct`, `djOracle_correct`, `gadgetPaper_correct`, …). `survey_basis_rows.py`
  keys on the stem and would count a point instance as equal to those, which would overstate the
  corpus. ⇒ **the row is NOT counted closed until this is generic.**

  ## ⚠⚠⚠ AND THE DEBT IS `d` **AND `T` AND `W`** — AN EARLIER DRAFT OF THIS HEADER SAID "`d`" ALONE

  An adversarial re-check found what that draft hid, and it is the thing that would have turned a
  later rename into a false green. **`ctx2` also pins the QROM TABLE TO A CONSTANT**:
  `ListDriver.lean:656` `arrs := [("T", fun _ => ((1:Nat):ℂ))]`, matched circuit-side by
  `aenvT := [("T", fun _ => 1)]` — i.e. `T = [1,1,1,1]`. It pins `W = 2` and the whole wire layout
  (`addrBase 0, ancBase 2, posBase 4, posStride 1, ctlW 6, cb 7`) too.

  At a CONSTANT table the `ensures` value `xorLow(W, y, u*T[tOff+base+k])` **does not depend on the
  address `k`**, so the block's entire data action collapses — which is exactly what this file's own
  `outVec_is_cnot` says: `outVec = uc_eval (CNOT 6 4) * inVec`. ⇒ **the row proved here never
  exercises the address→data dependence that is the whole point of a QROM.** A circuit that ignored
  the address band satisfies it: measured, a bare `Com.embedU (BaseUCom.CNOT 6 4)` — one gate, no
  address register, no ancilla, no measurement — meets the same `specTriple` at every admitted
  `(jy < 4, ju < 2)` and six α, residual EXACTLY `0.0`.

  ⇒ **DO NOT rename to `_correct` on freeing `d` alone.** The generalisation must free `T` (or at
  minimum instantiate a NON-CONSTANT one) or the ledger gains a row that a single CNOT satisfies.
  ★ The sibling `LookupD1.lean`, landed in the SAME commit, DID pick a non-constant table
  (`T = [1,2]`, and its two lowered leaves genuinely differ) and says so in its header. The standard
  was applied to one file and not the other; this note is the correction.

  ⚠ Also not a theorem anywhere: `SProp'.holds lkDefs 64 ctx2 lkSegReq.requires`. `ctx2` IS admitted
  by all thirteen of the seg block's conjuncts (checked), and `CohD2.lkCoh_requires_holds_at_d2`
  proves it for `lkCohReq`'s TEN — but that is a different block. `ListDriver.lean:647` §5b asserts
  the seg version in prose. It cannot cause vacuity (`specTriple` never consumes `requires`), but it
  is asserted and unproved.

  ★ AND IT CLOSES A SECOND ROW THE SAME WAY: `CohD2.lkCohResidual_of_lkSegResidual` shows
  `unaryQROMCoh`'s residual IS `lkSegResidual` at `ju = 1`, so `unaryQROMCoh_row_at_d2` follows
  with no further circuit work.

  ## THREE FINDINGS FROM THE PROOF, WORTH KEEPING
  1. **THE OUTER AND INNER LEVELS ARE THE SAME LEMMA.** At `d = 2` the recursion's net data
     unitary at depth `d-1` is a single `CX(an,tg)`, so the outer prefix has the SAME five-gate
     shape as the inner one. One parametric `block_run` is instantiated three times — no
     per-level bespoke proof.
  2. ⚠ **THE `when` BODY'S `CZ` IS NOT A GLOBAL PHASE AND MUST NOT BE DROPPED.** `branch1` shows
     the `|1⟩` ancilla branch carries `(-1)^(f ct ∧ f ad)` — a sign that DEPENDS on the address,
     hence a RELATIVE phase inside the `k`-superposition. `recC5` (`Bd·X_r·Bd = X_r`) cancels it.
     Reading `H;CX;H` as invisible breaks the DATA marginal, not merely a phase.
     (`LookupStructure.demoCorr_on_basis` may drop it only because its state is a single label.)
  3. ★ **`posOut` IS THE EXACT LINE WHERE `u < 2` IS LOAD-BEARING** — `|u⟩_q[ctlW]` is a one-wire
     band so the `assumes` sees only `testBit u 0`, while `xorLow(W,y,u*T[k])` sees `testBit u 1`
     too. This is `SegCohD2.lkSeg_run_hypothesis_is_unsatisfiable` from the constructive side, and
     it is why the bounds in the binder prefix are part of the claim.

  ⚠ `f_to_vec_CCX` (`Core/GateDecompositions.lean:81`) IS axiom-clean despite a docstring saying
  "modulo CCX_PHASE_CANCEL sorry" — verified by `#print axioms`. Do not route around it.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Examples.Lookup.SegCohD2
import FormalRV.Examples.Lookup.CohD2
import FormalRV.Core.GateDecompositions
import FormalRV.Arithmetic.Correctness
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.QPE.ControlledGates
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace FormalRV.Examples.Lookup.SegCohD2Run

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.SegCohD2
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §A-§F THE CIRCUIT -/

/-- the unitary prefix of one measure-uncompute block. -/
noncomputable def vU (an ct ad tg : Nat) : Square 10 :=
  uc_eval (BaseUCom.CNOT ct an : BaseUCom 10) *
    (uc_eval (BaseUCom.CNOT an tg : BaseUCom 10) *
      (uc_eval (BaseUCom.CNOT ct an : BaseUCom 10) *
        (uc_eval (BaseUCom.CNOT an tg : BaseUCom 10) * uc_eval (BaseUCom.CCX ct ad an : BaseUCom 10))))

theorem vU_basis (an ct ad tg : Nat)
    (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg)
    (f : Nat → Bool) (hf : f an = false) :
    vU an ct ad tg * f_to_vec 10 f
      = f_to_vec 10 (update (update f tg (xor (f tg) (f ct))) an (f ct && f ad)) := by
  simp only [vU, Matrix.mul_assoc]
  rw [f_to_vec_CCX 10 ct ad an f hct had han h1 h2 h3]
  rw [f_to_vec_CNOT_proved 10 an tg _ han htg h4]
  rw [f_to_vec_CNOT_proved 10 ct an _ hct han h2]
  rw [f_to_vec_CNOT_proved 10 an tg _ han htg h4]
  rw [f_to_vec_CNOT_proved 10 ct an _ hct han h2]
  have k1 := h1; have k2 := h2; have k3 := h3; have k4 := h4; have k5 := h5; have k6 := h6
  have j1 := Ne.symm h1; have j2 := Ne.symm h2; have j3 := Ne.symm h3
  have j4 := Ne.symm h4; have j5 := Ne.symm h5; have j6 := Ne.symm h6
  refine f_to_vec_congr 10 _ _ (fun i _ => ?_)
  by_cases hia : i = an
  · subst hia
    rcases hc : f ct <;> rcases hd : f ad <;>
      simp [update, hf, hc, hd, k1, k2, k3, k4, k5, k6, j1, j2, j3, j4, j5, j6]
  · by_cases hit : i = tg
    · subst hit
      rcases hc : f ct <;> rcases hd : f ad <;> rcases ht : f i <;>
        simp [update, hf, hc, hd, ht, hia, k1, k2, k3, k4, k5, k6, j1, j2, j3, j4, j5, j6]
    · simp [update, hia, hit]

/-! ## the `when` body -/

/-- `√2/2`, exactly as `f_to_vec_H_uc_eval` produces it. -/
noncomputable def hh : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem hh_sq : hh * hh = (2 : ℂ)⁻¹ := by
  show ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = _
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  field_simp
  rw [pow_two, h2]

theorem hh_star : (starRingEnd ℂ) hh = hh := by
  show (starRingEnd ℂ) ((Real.sqrt 2 : ℂ) / 2) = _
  rw [map_div₀, Complex.conj_ofReal, map_ofNat]
  rfl

/-- the matrix of the `when` body `H ad ; CX ct ad ; H ad ; X an`. -/
noncomputable def bodyM (an ct ad : Nat) : Square 10 :=
  uc_eval (BaseUCom.X an : BaseUCom 10) * uc_eval (BaseUCom.CZ ct ad : BaseUCom 10)

theorem bodyM_basis (an ct ad : Nat) (han : an < 10) (hct : ct < 10) (had : ad < 10)
    (h1 : ct ≠ ad) (f : Nat → Bool) :
    bodyM an ct ad * f_to_vec 10 f
      = (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec 10 (update f an (!f an)) := by
  simp only [bodyM, Matrix.mul_assoc]
  rw [f_to_vec_CZ 10 ct ad hct had h1 f, Matrix.mul_smul, f_to_vec_X_uc_eval 10 an han f]

/-! ## the two branch identities -/

theorem branch0 (an ct ad tg : Nat)
    (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg) :
    BaseUCom.proj an 10 false
        * (uc_eval (BaseUCom.H an : BaseUCom 10) * (vU an ct ad tg * BaseUCom.proj an 10 false))
      = hh • (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj an 10 false) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec 10 an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vU_basis an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6 f hfa,
        f_to_vec_H_uc_eval 10 an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_CNOT_proved 10 ct tg f hct htg h5]
      rw [update_eq, update_idem, update_idem]
      rw [proj_false_on_f_to_vec 10 an han (update (update f tg (xor (f tg) (f ct))) an false),
        proj_false_on_f_to_vec 10 an han (update (update f tg (xor (f tg) (f ct))) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, add_zero]
      rw [show update (update f tg (xor (f tg) (f ct))) an false
            = update f tg (xor (f tg) (f ct)) from by
          rw [show (false : Bool) = (update f tg (xor (f tg) (f ct))) an from by
            rw [update_neq _ _ _ _ h4, hfa], update_self]]
      rfl

theorem branch1 (an ct ad tg : Nat)
    (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg) :
    BaseUCom.proj an 10 true
        * (uc_eval (BaseUCom.H an : BaseUCom 10) * (vU an ct ad tg * BaseUCom.proj an 10 false))
      = hh • (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj an 10 false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec 10 an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vU_basis an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6 f hfa,
        f_to_vec_H_uc_eval 10 an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_CNOT_proved 10 ct tg f hct htg h5]
      rw [update_eq, update_idem, update_idem]
      rw [proj_true_on_f_to_vec 10 an han (update (update f tg (xor (f tg) (f ct))) an false),
        proj_true_on_f_to_vec 10 an han (update (update f tg (xor (f tg) (f ct))) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, zero_add]
      rw [bodyM_basis an ct ad han hct had h1 (update f tg (xor (f tg) (f ct)))]
      rw [update_neq _ _ _ _ h5, update_neq _ _ _ _ h6,
        update_neq _ _ _ _ h4, hfa]
      simp only [Bool.not_false]
      rw [smul_smul]
      congr 1
      show _ = ((Real.sqrt 2 : ℂ) / 2) * _
      ring


/-! ## the record-wire identities -/

section Rec
variable (an ct ad tg r : Nat)

theorem recC3 (hct : ct < 10) (htg : tg < 10) (hr : r < 10) (h5 : ct ≠ tg) (hrt : r ≠ tg) :
    BaseUCom.proj r 10 false
        * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false)
      = uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec 10 r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved 10 ct tg f hct htg h5,
        proj_false_on_f_to_vec 10 r hr, update_neq _ _ _ _ hrt, hfr]
      simp

theorem recC4 (hct : ct < 10) (htg : tg < 10) (hr : r < 10) (h5 : ct ≠ tg) (hrt : r ≠ tg) :
    BaseUCom.proj r 10 true
        * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false) = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec 10 r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved 10 ct tg f hct htg h5,
        proj_true_on_f_to_vec 10 r hr, update_neq _ _ _ _ hrt, hfr]
      simp

theorem recC1 (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10) (hr : r < 10)
    (h1 : ct ≠ ad) (h5 : ct ≠ tg) (hrt : r ≠ tg) (hra : r ≠ an) :
    BaseUCom.proj r 10 true
        * (uc_eval (BaseUCom.X r : BaseUCom 10)
            * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false)))
      = uc_eval (BaseUCom.X r : BaseUCom 10)
          * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec 10 r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (update f tg (xor (f tg) (f ct))) an
            (!(update f tg (xor (f tg) (f ct))) an)) r = false := by
        rw [update_neq _ _ _ _ hra, update_neq _ _ _ _ hrt, hfr]
      rw [f_to_vec_CNOT_proved 10 ct tg f hct htg h5,
        bodyM_basis an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval 10 r hr, proj_true_on_f_to_vec 10 r hr,
        update_eq, hg]
      simp

theorem recC2 (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10) (hr : r < 10)
    (h1 : ct ≠ ad) (h5 : ct ≠ tg) (hrt : r ≠ tg) (hra : r ≠ an) :
    BaseUCom.proj r 10 false
        * (uc_eval (BaseUCom.X r : BaseUCom 10)
            * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * BaseUCom.proj r 10 false)))
      = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec 10 r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (update f tg (xor (f tg) (f ct))) an
            (!(update f tg (xor (f tg) (f ct))) an)) r = false := by
        rw [update_neq _ _ _ _ hra, update_neq _ _ _ _ hrt, hfr]
      rw [f_to_vec_CNOT_proved 10 ct tg f hct htg h5,
        bodyM_basis an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval 10 r hr, proj_false_on_f_to_vec 10 r hr,
        update_eq, hg]
      simp

theorem recC5 (han : an < 10) (hct : ct < 10) (had : ad < 10) (hr : r < 10)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) :
    bodyM an ct ad * (uc_eval (BaseUCom.X r : BaseUCom 10) * bodyM an ct ad) = uc_eval (BaseUCom.X r : BaseUCom 10) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [bodyM_basis an ct ad han hct had h1 f, Matrix.mul_smul,
    f_to_vec_X_uc_eval 10 r hr, Matrix.mul_smul]
  rw [show update (update f an (!f an)) r (!(update f an (!f an)) r)
        = update (update f r (!f r)) an (!f an) from by
      rw [update_neq f an r (!f an) hra]
      exact update_comm f an r (!f an) (!f r) (Ne.symm hra)]
  rw [bodyM_basis an ct ad han hct had h1, smul_smul]
  rw [update_neq _ _ _ _ h2, update_neq _ _ _ _ (Ne.symm hrc),
    update_neq _ _ _ _ h3, update_neq _ _ _ _ (Ne.symm hrd),
    update_eq, Bool.not_not]
  have hfin : update (update (update f r (!f r)) an (!f an)) an (f an) = update f r (!f r) := by
    rw [update_idem]
    have hx : (update f r (!f r)) an = f an := update_neq f r an (!f r) (Ne.symm hra)
    rw [← hx, update_self]
  rw [hfin, f_to_vec_X_uc_eval 10 r hr f]
  cases hb : (f ct && f ad) <;> simp

end Rec

/-! ## density bookkeeping -/

theorem cEval_embedU_pure (U : BaseUCom 10) (v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (v * vᴴ) = (uc_eval U * v) * (uc_eval U * v)ᴴ := by
  show uc_eval U * (v * vᴴ) * (uc_eval U)ᴴ = _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem outerSmul (c : ℂ) (x : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    (c • x) * (c • x)ᴴ = (c * (starRingEnd ℂ) c) • (x * xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem outerOfMul (P : Matrix (Fin (2 ^ 10)) (Fin (2 ^ 10)) ℂ) (hP : Pᴴ = P)
    (x : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    (P * x) * (P * x)ᴴ = P * (x * xᴴ) * P := by
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

theorem cEvalMeasPure1 (m : Nat) (T E : BaseCom 10) (x : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ)
      = c_eval T ((BaseUCom.proj m 10 true * x) * (BaseUCom.proj m 10 true * x)ᴴ)
        + c_eval E ((BaseUCom.proj m 10 false * x) * (BaseUCom.proj m 10 false * x)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose,
    ← outerOfMul _ (BaseUCom.proj_conjTranspose m 10 true) x,
    ← outerOfMul _ (BaseUCom.proj_conjTranspose m 10 false) x]

theorem cEvalMeasPure2 (m : Nat) (T E : BaseCom 10) (x y : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ + y * yᴴ)
      = c_eval T ((BaseUCom.proj m 10 true * x) * (BaseUCom.proj m 10 true * x)ᴴ
                  + (BaseUCom.proj m 10 true * y) * (BaseUCom.proj m 10 true * y)ᴴ)
        + c_eval E ((BaseUCom.proj m 10 false * x) * (BaseUCom.proj m 10 false * x)ᴴ
                  + (BaseUCom.proj m 10 false * y) * (BaseUCom.proj m 10 false * y)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas, BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul,
    ← outerOfMul _ (BaseUCom.proj_conjTranspose m 10 true),
    ← outerOfMul _ (BaseUCom.proj_conjTranspose m 10 false)]


/-! ## the block, as a `BaseCom` -/

noncomputable def bodyCom (an ct ad : Nat) : BaseCom 10 :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad))
      (Com.useq (Com.embedU (BaseUCom.H ad)) (Com.embedU (BaseUCom.X an))))

noncomputable def blockCom (an ct ad r : Nat) : BaseCom 10 :=
  Com.useq (Com.embedU (BaseUCom.H an))
    (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (bodyCom an ct ad) Com.cskip))

theorem bodyCom_pure (an ct ad : Nat) (x : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    c_eval (bodyCom an ct ad) (x * xᴴ)
      = (bodyM an ct ad * x) * (bodyM an ct ad * x)ᴴ := by
  have hcz : uc_eval (BaseUCom.CZ ct ad : BaseUCom 10)
      = uc_eval (BaseUCom.H ad : BaseUCom 10) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom 10) * uc_eval (BaseUCom.H ad : BaseUCom 10) := rfl
  have hb : bodyM an ct ad * x
      = uc_eval (BaseUCom.X an : BaseUCom 10) * (uc_eval (BaseUCom.H ad : BaseUCom 10)
          * (uc_eval (BaseUCom.CNOT ct ad : BaseUCom 10) * (uc_eval (BaseUCom.H ad : BaseUCom 10) * x))) := by
    simp only [bodyM, hcz, Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.X an)) (c_eval (Com.embedU (BaseUCom.H ad))
        (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
          (c_eval (Com.embedU (BaseUCom.H ad)) (x * xᴴ)))) = _
  rw [cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, hb]

/-! ## ★★★★★★ THE BLOCK RUN — two equal-weight branches differing by an `X` on the record -/

theorem block_run (an ct ad tg r : Nat)
    (han : an < 10) (hct : ct < 10) (had : ad < 10) (htg : tg < 10) (hr : r < 10)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (h4 : an ≠ tg) (h5 : ct ≠ tg) (h6 : ad ≠ tg)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) (hrt : r ≠ tg)
    (v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ)
    (hva : BaseUCom.proj an 10 false * v = v)
    (hvr : BaseUCom.proj r 10 false * v = v) :
    c_eval (blockCom an ct ad r) ((vU an ct ad tg * v) * (vU an ct ad tg * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)
            * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom 10) * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v))
            * (uc_eval (BaseUCom.X r : BaseUCom 10) * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v))ᴴ) := by
  have hP0 : BaseUCom.proj an 10 false
      * (uc_eval (BaseUCom.H an : BaseUCom 10) * (vU an ct ad tg * v))
        = hh • (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v) := by
    have h := congrArg (fun M : Square 10 => M * v)
      (branch0 an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hP1 : BaseUCom.proj an 10 true
      * (uc_eval (BaseUCom.H an : BaseUCom 10) * (vU an ct ad tg * v))
        = hh • (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)) := by
    have h := congrArg (fun M : Square 10 => M * v)
      (branch1 an ct ad tg han hct had htg h1 h2 h3 h4 h5 h6)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hQ0 : BaseUCom.proj r 10 false * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)
      = uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v := by
    have h := congrArg (fun M : Square 10 => M * v)
      (recC3 (ct := ct) (tg := tg) (r := r) hct htg hr h5 hrt)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hQ1 : BaseUCom.proj r 10 true * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v) = 0 := by
    have h := congrArg (fun M : Square 10 => M * v)
      (recC4 (ct := ct) (tg := tg) (r := r) hct htg hr h5 hrt)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hR1 : BaseUCom.proj r 10 true
      * (uc_eval (BaseUCom.X r : BaseUCom 10)
          * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)))
        = uc_eval (BaseUCom.X r : BaseUCom 10)
            * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)) := by
    have h := congrArg (fun M : Square 10 => M * v)
      (recC1 (an := an) (ct := ct) (ad := ad) (tg := tg) (r := r)
        han hct had htg hr h1 h5 hrt hra)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hR0 : BaseUCom.proj r 10 false
      * (uc_eval (BaseUCom.X r : BaseUCom 10)
          * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v))) = 0 := by
    have h := congrArg (fun M : Square 10 => M * v)
      (recC2 (an := an) (ct := ct) (ad := ad) (tg := tg) (r := r)
        han hct had htg hr h1 h5 hrt hra)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hbody : bodyM an ct ad
      * (uc_eval (BaseUCom.X r : BaseUCom 10)
          * (bodyM an ct ad * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v)))
        = uc_eval (BaseUCom.X r : BaseUCom 10) * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v) := by
    have h := congrArg (fun M : Square 10 => M * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom 10) * v))
      (recC5 (an := an) (ct := ct) (ad := ad) (r := r) han hct had hr h1 h2 h3 hra hrc hrd)
    simpa only [Matrix.mul_assoc] using h
  show c_eval (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (bodyCom an ct ad) Com.cskip))
      (c_eval (Com.embedU (BaseUCom.H an))
        ((vU an ct ad tg * v) * (vU an ct ad tg * v)ᴴ)) = _
  rw [cEval_embedU_pure, FormalRV.Framework.BaseCom.c_eval_useq]
  rw [cEvalMeasPure1 an, hP0, hP1, cEval_embedU_pure,
    FormalRV.Framework.BaseCom.c_eval_skip, Matrix.mul_smul]
  rw [cEvalMeasPure2 r]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    hR1, hQ1, hR0, hQ0]
  simp only [smul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [FormalRV.Framework.BaseCom.c_eval_skip, bodyCom_pure, Matrix.mul_smul, hbody]
  rw [outerSmul, outerSmul, hh_star, hh_sq, add_comm]


/-! ## commutation on disjoint wires -/

theorem commMul {A B C : Square 10} (h1 : A * B = B * A) (h2 : A * C = C * A) :
    A * (B * C) = (B * C) * A := by
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

theorem pushComm {A M : Square 10} {v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ} (h : A * M = M * A) :
    A * (M * v) = M * (A * v) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem pushCommAll {A M : Square 10} (h : A * M = M * A) :
    ∀ v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ, A * (M * v) = M * (A * v) := fun _ => pushComm h

theorem suppPush (w : Nat) (M : Square 10) (v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ)
    (hc : BaseUCom.proj w 10 false * M = M * BaseUCom.proj w 10 false)
    (hv : BaseUCom.proj w 10 false * v = v) :
    BaseUCom.proj w 10 false * (M * v) = M * v := by
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hv]

theorem X_CNOT (w a b : Nat) (hw : w < 10) (ha : a < 10) (hb : b < 10)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    uc_eval (BaseUCom.X w : BaseUCom 10) * uc_eval (BaseUCom.CNOT a b : BaseUCom 10)
      = uc_eval (BaseUCom.CNOT a b : BaseUCom 10) * uc_eval (BaseUCom.X w : BaseUCom 10) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CNOT_proved 10 a b f ha hb hab, f_to_vec_X_uc_eval 10 w hw,
    f_to_vec_X_uc_eval 10 w hw f, f_to_vec_CNOT_proved 10 a b _ ha hb hab,
    update_neq _ _ _ _ hwb, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb)]
  exact congrArg _ (update_comm f b w _ _ (Ne.symm hwb))

theorem X_CCX (w a b c : Nat) (hw : w < 10) (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    uc_eval (BaseUCom.X w : BaseUCom 10) * uc_eval (BaseUCom.CCX a b c : BaseUCom 10)
      = uc_eval (BaseUCom.CCX a b c : BaseUCom 10) * uc_eval (BaseUCom.X w : BaseUCom 10) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CCX 10 a b c f ha hb hc hab hac hbc, f_to_vec_X_uc_eval 10 w hw,
    f_to_vec_X_uc_eval 10 w hw f, f_to_vec_CCX 10 a b c _ ha hb hc hab hac hbc,
    update_neq _ _ _ _ hwc, update_neq _ _ _ _ (Ne.symm hwa), update_neq _ _ _ _ (Ne.symm hwb),
    update_neq _ _ _ _ (Ne.symm hwc)]
  exact congrArg _ (update_comm f c w _ _ (Ne.symm hwc))

theorem X_X (w w' : Nat) (h : w ≠ w') :
    uc_eval (BaseUCom.X w : BaseUCom 10) * uc_eval (BaseUCom.X w' : BaseUCom 10)
      = uc_eval (BaseUCom.X w' : BaseUCom 10) * uc_eval (BaseUCom.X w : BaseUCom 10) := by
  rw [uc_eval_X_eq, uc_eval_X_eq]
  exact pad_u_disjoint_comm' 10 w w' σx σx h

theorem PR_X (w w' : Nat) (h : w ≠ w') :
    BaseUCom.proj w 10 false * uc_eval (BaseUCom.X w' : BaseUCom 10)
      = uc_eval (BaseUCom.X w' : BaseUCom 10) * BaseUCom.proj w 10 false := by
  rw [uc_eval_X_eq, proj_eq_pad]
  exact pad_u_disjoint_comm' 10 w w' _ σx h

theorem PR_CNOT (w a b : Nat) (hw : w < 10) (ha : a < 10) (hb : b < 10)
    (hab : a ≠ b) (hwb : w ≠ b) :
    BaseUCom.proj w 10 false * uc_eval (BaseUCom.CNOT a b : BaseUCom 10)
      = uc_eval (BaseUCom.CNOT a b : BaseUCom 10) * BaseUCom.proj w 10 false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CNOT_proved 10 a b f ha hb hab, proj_false_on_f_to_vec 10 w hw,
    proj_false_on_f_to_vec 10 w hw f, update_neq _ _ _ _ hwb]
  cases hfw : f w with
  | true => simp
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CNOT_proved 10 a b f ha hb hab]

theorem PR_CCX (w a b c : Nat) (hw : w < 10) (ha : a < 10) (hb : b < 10) (hc : c < 10)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hwc : w ≠ c) :
    BaseUCom.proj w 10 false * uc_eval (BaseUCom.CCX a b c : BaseUCom 10)
      = uc_eval (BaseUCom.CCX a b c : BaseUCom 10) * BaseUCom.proj w 10 false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [f_to_vec_CCX 10 a b c f ha hb hc hab hac hbc, proj_false_on_f_to_vec 10 w hw,
    proj_false_on_f_to_vec 10 w hw f, update_neq _ _ _ _ hwc]
  cases hfw : f w with
  | true => simp
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [f_to_vec_CCX 10 a b c f ha hb hc hab hac hbc]

theorem xConj_pureV (w : Nat) (y : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    xConj 10 w (y * yᴴ)
      = (uc_eval (BaseUCom.X w : BaseUCom 10) * y)
        * (uc_eval (BaseUCom.X w : BaseUCom 10) * y)ᴴ := by
  rw [uc_eval_X_eq,
    outerOfMul _ (by rw [pad_u_conjTranspose, σx_conjTranspose]) y]
  rfl


/-! ## the whole channel -/

noncomputable def innerCom (r : Nat) : BaseCom 10 :=
  Com.useq (Com.embedU (FormalRV.BQAlgo.Gate.toUCom 10 (Gate.CCX 3 0 2)))
    (Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) (Com.embedU (BaseUCom.CNOT 2 4)))
      (Com.useq (Com.embedU (BaseUCom.CNOT 3 2))
        (Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) (Com.embedU (BaseUCom.CNOT 2 4)))
          (Com.useq (Com.embedU (BaseUCom.CNOT 3 2)) (blockCom 2 3 0 r)))))

noncomputable def segCom : BaseCom 10 :=
  Com.useq (Com.embedU (FormalRV.BQAlgo.Gate.toUCom 10 (Gate.CCX 6 1 3)))
    (Com.useq (innerCom 7)
      (Com.useq (Com.embedU (BaseUCom.CNOT 6 3))
        (Com.useq (innerCom 8)
          (Com.useq (Com.embedU (BaseUCom.CNOT 6 3)) (blockCom 3 6 1 9)))))

/-- ★★★★★★ **THE LOWERING IS THIS TERM** — `rfl` against `lkSegC`. -/
theorem segCom_pin : lkSegC = segCom := rfl

theorem innerCom_pure (r : Nat) (x : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ) :
    c_eval (innerCom r) (x * xᴴ)
      = c_eval (blockCom 2 3 0 r) ((vU 2 3 0 4 * x) * (vU 2 3 0 4 * x)ᴴ) := by
  have hv : uc_eval (BaseUCom.CNOT 3 2 : BaseUCom 10)
      * (uc_eval (BaseUCom.CNOT 2 4 : BaseUCom 10)
        * (uc_eval (BaseUCom.CNOT 3 2 : BaseUCom 10)
          * (uc_eval (BaseUCom.CNOT 2 4 : BaseUCom 10)
            * (uc_eval (BaseUCom.CCX 3 0 2 : BaseUCom 10) * x))))
      = vU 2 3 0 4 * x := by
    simp only [vU, Matrix.mul_assoc]
  show c_eval (blockCom 2 3 0 r)
      (c_eval (Com.embedU (BaseUCom.CNOT 3 2 : BaseUCom 10))
        (c_eval (Com.embedU (BaseUCom.CNOT 2 4 : BaseUCom 10))
          (c_eval (Com.embedU (BaseUCom.CNOT 3 2 : BaseUCom 10))
            (c_eval (Com.embedU (BaseUCom.CNOT 2 4 : BaseUCom 10))
              (c_eval (Com.embedU (BaseUCom.CCX 3 0 2 : BaseUCom 10)) (x * xᴴ)))))) = _
  rw [cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure,
    cEval_embedU_pure, hv]

/-- ★★★★★ **ONE RECURSIVE LEVEL** — the net data unitary is `CX(3,4)`. -/
theorem inner_run (r : Nat) (hr : r < 10) (hra : r ≠ 2) (hrc : r ≠ 3) (hrd : r ≠ 0) (hrt : r ≠ 4)
    (y : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ)
    (hy2 : BaseUCom.proj 2 10 false * y = y)
    (hyr : BaseUCom.proj r 10 false * y = y) :
    c_eval (innerCom r) (y * yᴴ)
      = (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * y)
            * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * y)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom 10)
              * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * y))
            * (uc_eval (BaseUCom.X r : BaseUCom 10)
              * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * y))ᴴ) := by
  rw [innerCom_pure r y]
  exact block_run 2 3 0 4 r (by norm_num) (by norm_num) (by norm_num) (by norm_num) hr
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hra hrc hrd hrt y hy2 hyr

theorem X_vU (w : Nat) (hw : w < 10) (hw1 : w ≠ 1) (hw3 : w ≠ 3) (hw4 : w ≠ 4) (hw6 : w ≠ 6) :
    uc_eval (BaseUCom.X w : BaseUCom 10) * vU 3 6 1 4
      = vU 3 6 1 4 * uc_eval (BaseUCom.X w : BaseUCom 10) := by
  simp only [vU]
  exact commMul (X_CNOT w 6 3 hw (by norm_num) (by norm_num) (by norm_num) hw6 hw3)
    (commMul (X_CNOT w 3 4 hw (by norm_num) (by norm_num) (by norm_num) hw3 hw4)
      (commMul (X_CNOT w 6 3 hw (by norm_num) (by norm_num) (by norm_num) hw6 hw3)
        (commMul (X_CNOT w 3 4 hw (by norm_num) (by norm_num) (by norm_num) hw3 hw4)
          (X_CCX w 6 1 3 hw (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) hw6 hw1 hw3))))


/-! ## ★★★★★★★ THE RUN OF THE WHOLE BLOCK -/

theorem seg_run (v : Matrix (Fin (2 ^ 10)) (Fin 1) ℂ)
    (hv2 : BaseUCom.proj 2 10 false * v = v) (hv3 : BaseUCom.proj 3 10 false * v = v)
    (hv7 : BaseUCom.proj 7 10 false * v = v) (hv8 : BaseUCom.proj 8 10 false * v = v) (hv9 : BaseUCom.proj 9 10 false * v = v) :
    c_eval segCom (v * vᴴ)
      = branchSum 10 (allMasks [7, 8, 9])
          ((8 : ℂ)⁻¹ • ((uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v) * (uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v)ᴴ)) := by
  have S1 : BaseUCom.proj 2 10 false * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v) = uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v :=
    suppPush 2 _ _ (PR_CCX 2 6 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hv2
  have S2 : BaseUCom.proj 7 10 false * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v) = uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v :=
    suppPush 7 _ _ (PR_CCX 7 6 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hv7
  have S3 : BaseUCom.proj 2 10 false * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))) = uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)) :=
    suppPush 2 _ _ (PR_CNOT 2 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (suppPush 2 _ _ (PR_CNOT 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) S1)
  have S4 : BaseUCom.proj 8 10 false * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))) = uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)) :=
    suppPush 8 _ _ (PR_CNOT 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (suppPush 8 _ _ (PR_CNOT 8 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        (suppPush 8 _ _ (PR_CCX 8 6 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) hv8))
  have S5 : BaseUCom.proj 2 10 false * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)))) = uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))) := suppPush 2 _ _ (PR_X 2 7 (by norm_num)) S3
  have S6 : BaseUCom.proj 8 10 false * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)))) = uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))) := suppPush 8 _ _ (PR_X 8 7 (by norm_num)) S4
  have S8a : BaseUCom.proj 3 10 false * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * v := suppPush 3 _ _ (PR_X 3 8 (by norm_num)) hv3
  have S8b : BaseUCom.proj 9 10 false * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * v := suppPush 9 _ _ (PR_X 9 8 (by norm_num)) hv9
  have S9a : BaseUCom.proj 3 10 false * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 7 : BaseUCom 10) * v := suppPush 3 _ _ (PR_X 3 7 (by norm_num)) hv3
  have S9b : BaseUCom.proj 9 10 false * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 7 : BaseUCom 10) * v := suppPush 9 _ _ (PR_X 9 7 (by norm_num)) hv9
  have S10a : BaseUCom.proj 3 10 false * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v)) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) := suppPush 3 _ _ (PR_X 3 8 (by norm_num)) S9a
  have S10b : BaseUCom.proj 9 10 false * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v)) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) := suppPush 9 _ _ (PR_X 9 8 (by norm_num)) S9b
  have hT1 : uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)))) = vU 3 6 1 4 * v := by simp only [vU, Matrix.mul_assoc]
  have hT2 : uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))))) = vU 3 6 1 4 * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * v) := by
    rw [pushComm (X_CNOT 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm, hT1]
    exact pushComm (X_vU 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hT3 : uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v))))) = vU 3 6 1 4 * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) := by
    rw [pushComm (X_CNOT 7 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm, pushComm (X_CNOT 7 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm, hT1]
    exact pushComm (X_vU 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hT4 : uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 3 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 3 4 : BaseUCom 10) * (uc_eval (BaseUCom.CCX 6 1 3 : BaseUCom 10) * v)))))) = vU 3 6 1 4 * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v)) := by
    rw [pushComm (X_CNOT 8 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm, hT3]
    exact pushComm (X_vU 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  show c_eval (blockCom 3 6 1 9)
      (c_eval (Com.embedU (BaseUCom.CNOT 6 3 : BaseUCom 10))
        (c_eval (innerCom 8)
          (c_eval (Com.embedU (BaseUCom.CNOT 6 3 : BaseUCom 10))
            (c_eval (innerCom 7)
              (c_eval (Com.embedU (BaseUCom.CCX 6 1 3 : BaseUCom 10)) (v * vᴴ)))))) = _
  rw [cEval_embedU_pure]
  rw [inner_run 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ S1 S2]
  simp only [FormalRV.Framework.BaseCom.c_eval_add, FormalRV.Framework.BaseCom.c_eval_smul,
    cEval_embedU_pure]
  rw [pushComm (X_CNOT 7 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm]
  rw [inner_run 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ S3 S4, inner_run 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ S5 S6]
  simp only [FormalRV.Framework.BaseCom.c_eval_add, FormalRV.Framework.BaseCom.c_eval_smul,
    cEval_embedU_pure]
  rw [hT1, hT2, hT3, hT4]
  rw [block_run 3 6 1 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) v hv3 hv9]
  rw [block_run 3 6 1 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (uc_eval (BaseUCom.X 8 : BaseUCom 10) * v) S8a S8b]
  rw [block_run 3 6 1 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) S9a S9b]
  rw [block_run 3 6 1 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v)) S10a S10b]
  have hE8 : uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v) :=
    pushComm (X_CNOT 8 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have hE7 : uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v) = uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v) :=
    pushComm (X_CNOT 7 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm
  have hE87 : uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * (uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * v)) = uc_eval (BaseUCom.X 8 : BaseUCom 10) * (uc_eval (BaseUCom.X 7 : BaseUCom 10) * (uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * v)) := by
    rw [pushComm (X_CNOT 8 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).symm, hE7]
  rw [hE8, hE7, hE87]
  rw [show allMasks [7, 8, 9] = [[], [9], [8], [8, 9], [7], [7, 9], [7, 8], [7, 8, 9]] from rfl]
  simp only [branchSum_cons, branchSum_nil, flipBy_cons, flipBy_nil, add_zero,
    xConj_smul, xConj_pureV]
  simp only [pushCommAll (X_X 9 8 (by norm_num)), pushCommAll (X_X 9 7 (by norm_num)),
    pushCommAll (X_X 8 7 (by norm_num))]
  simp only [smul_add, smul_smul]
  rw [show ((2:ℂ)⁻¹ * ((2:ℂ)⁻¹ * (2:ℂ)⁻¹)) = (8:ℂ)⁻¹ from by norm_num]
  abel


/-! ## §G-§H THE SPEC -/

/-! ## §1 the two writers, off the parse -/

noncomputable def posBand : Band :=
  Band.strided .q (.var "posBase")
    (.add (.var "posBase") (.mul (.var "posStride") (.var "W"))) (.var "posStride")

noncomputable def wrapW (e : SExpr) : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.tensor
        (Writer.ketE (.var "k")
          (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
        (Writer.ketE e posBand))
      (Writer.ketConst false
        (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
    (Writer.ketE (.var "u") (Band.one .q (.var "ctlW")))

noncomputable def preW : Writer := wrapW (.var "y")

noncomputable def xorE : SExpr :=
  SExpr.app "xorLow"
    [.var "W", .var "y",
     SExpr.mul (.var "u") (SExpr.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "k")))]

noncomputable def postW : Writer := wrapW xorE

theorem preKet_pin :
    lkSegPreKet = Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
      (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w preW)) := rfl

theorem postKet_pin :
    lkSegKet = Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
      (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w postW)) := rfl

theorem preW_isBasis : isBasisWriter preW = true := rfl
theorem postW_isBasis : isBasisWriter postW = true := rfl

/-! ## §2 the `toVec` normal form of a `Σ k . α(k) * basisWriter` -/

theorem flatMap_singleton {α β : Type} (f : α → β) :
    ∀ (l : List α), l.flatMap (fun a => [f a]) = l.map f
  | []     => rfl
  | a :: t => by rw [List.flatMap_cons, flatMap_singleton f t]; rfl

theorem bindPure {α β : Type} (f : α → β) (l : List α) :
    (l >>= fun a => pure (f a)) = l.map f := flatMap_singleton f l

theorem toVec_sumBasis (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (nm : String) (bd : SExpr) (anm : String) (ie : SExpr) (W : Writer)
    (hW : isBasisWriter W = true) (n : Nat) (hn : toN (SExpr.evalF de fuel c bd) = n) :
    Ket.toVec de fuel c dim (.sum nm bd (.smul (SExpr.amp anm ie) (.w W)))
      = ((List.range n).map (fun j =>
          (SExpr.evalF de fuel (c.withVar nm ((j : Nat) : ℂ)) (SExpr.amp anm ie) * 1)
            • f_to_vec dim
                (basisOf de fuel (c.withVar nm ((j : Nat) : ℂ)) W (fun _ => false)))).sum := by
  have hsing : ∀ (c' : Ctx) (f : BasisFn),
      Writer.denote de fuel c' W f = [((1 : ℂ), basisOf de fuel c' W f)] :=
    fun c' f => denote_singleton_of_isBasis de fuel c' W hW f
  have hd : Ket.denote de fuel c (.sum nm bd (.smul (SExpr.amp anm ie) (.w W))) (fun _ => false)
      = (List.range n).map (fun j =>
          (SExpr.evalF de fuel (c.withVar nm ((j : Nat) : ℂ)) (SExpr.amp anm ie) * 1,
           basisOf de fuel (c.withVar nm ((j : Nat) : ℂ)) W (fun _ => false))) := by
    simp only [Ket.denote, hsing, hn, List.map_cons, List.map_nil, flatMap_singleton,
      bindPure, List.map_map, Function.comp_def]
  show ((Ket.denote de fuel c _ (fun _ => false)).map (fun p => p.1 • f_to_vec dim p.2)).sum = _
  rw [hd, List.map_map]
  rfl

/-! ## §3 the four-term normal forms -/

theorem nK (jy ju : Nat) (g : ℕ → ℂ) :
    toN (SExpr.evalF lkDefs 64 (ctxAt jy ju g) ((SExpr.lit 2).pow (SExpr.var "d"))) = 4 := by
  simp [ctxAt, ctx2, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]
  norm_num
  rfl

noncomputable def cK (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (ctxAt jy ju g).withVar "k" ((j : Nat) : ℂ)

theorem inVec_nf (jy ju : Nat) (g : ℕ → ℂ) :
    inVec jy ju g
      = ((List.range 4).map (fun j =>
          (SExpr.evalF lkDefs 64 (cK jy ju g j) (SExpr.amp "α" (.var "k")) * 1)
            • f_to_vec 10 (basisOf lkDefs 64 (cK jy ju g j) preW (fun _ => false)))).sum := by
  rw [inVec_eq, preKet_pin]
  exact toVec_sumBasis lkDefs 64 (ctxAt jy ju g) 10 "k" _ "α" _ preW preW_isBasis 4 (nK jy ju g)

theorem outVec_nf (jy ju : Nat) (g : ℕ → ℂ) :
    outVec jy ju g
      = ((List.range 4).map (fun j =>
          (SExpr.evalF lkDefs 64 (cK jy ju g j) (SExpr.amp "α" (.var "k")) * 1)
            • f_to_vec 10 (basisOf lkDefs 64 (cK jy ju g j) postW (fun _ => false)))).sum := by
  rw [outVec, postKet_pin]
  exact toVec_sumBasis lkDefs 64 (ctxAt jy ju g) 10 "k" _ "α" _ postW postW_isBasis 4 (nK jy ju g)


/-! ## §4 the basis functions -/

theorem mul_map_sum (U : Square 10) (a : Nat → ℂ) (F : Nat → BasisFn) : ∀ (l : List Nat),
    U * ((l.map (fun j => a j • f_to_vec 10 (F j))).sum)
      = (l.map (fun j => a j • (U * f_to_vec 10 (F j)))).sum
  | []     => by simp
  | j :: t => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul,
        mul_map_sum U a F t]

/-- ★★★★★ **THE BASIS ASSIGNMENT A `wrapW e` WRITES, WIRE BY WIRE.**  The pos value stays an
    UNEVALUATED `e`, so this one lemma serves both the `assumes` and the `ensures`. -/
theorem wrapW_at (e : SExpr) (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) (i : Nat) :
    basisOf lkDefs 64 (cK jy ju g j) (wrapW e) (fun _ => false) i
      = (if i = 0 then Nat.testBit j 0
         else if i = 1 then Nat.testBit j 1
         else if i = 4 then Nat.testBit (toN (SExpr.evalF lkDefs 64 (cK jy ju g j) e)) 0
         else if i = 5 then Nat.testBit (toN (SExpr.evalF lkDefs 64 (cK jy ju g j) e)) 1
         else if i = 6 then Nat.testBit ju 0
         else false) := by
  simp [wrapW, posBand, basisOf, cK, ctxAt, ctx2, Ctx.withVar, Band.wires,
    SExpr.evalF, Ctx.lookupVar, toN, toI, writeBits, setAt, four,
    List.range_succ, List.range_zero, List.zipIdx_nil, List.zipIdx_cons,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_nil]
  rcases Nat.lt_or_ge i 7 with h | h
  · interval_cases i <;> norm_num
  · have e0 : ¬ (i = 0) := by omega
    have e1 : ¬ (i = 1) := by omega
    have e2 : ¬ (i = 2) := by omega
    have e3 : ¬ (i = 3) := by omega
    have e4 : ¬ (i = 4) := by omega
    have e5 : ¬ (i = 5) := by omega
    have e6 : ¬ (i = 6) := by omega
    simp [e0, e1, e2, e3, e4, e5, e6]

/-- ★★★★★★ **`xorLow(W, y, u·T[…])` AT `d = 2` IS THE NAT XOR `y ^^^ u`** — evaluated off the
    parse (`find_xorLow`, `find_bit`), at every admitted `(y, u)`. -/
theorem xorVal (jy ju : Nat) (hjy : jy < 4) (hju : ju < 2) (g : ℕ → ℂ) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 (cK jy ju g j) xorE) = jy ^^^ ju := by
  interval_cases jy <;> interval_cases ju <;>
    simp [xorE, cK, ctxAt, ctx2, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr,
      toN, toI, find_bit, find_xorLow, cmpHolds, four,
      show ((2:ℂ) - 1) = 1 from by norm_num,
      show ((1:ℂ) - 1) = 0 from by norm_num] <;>
    norm_num [Int.emod_def, show Nat.xor 0 0 = 0 from rfl, show Nat.xor 0 1 = 1 from rfl,
      show Nat.xor 1 0 = 1 from rfl, show Nat.xor 1 1 = 0 from rfl] <;> rfl

/-- ★★★★★★ **AND ON THE TWO POS WIRES IT IS `y XOR u` / `y` — bit 1 of `u` IS INVISIBLE.**
    That is exactly why the row is FALSE at `u = 2` (`lkSeg_outVec_differs_u0_u2`) and TRUE on the
    binder range `u < 2`. -/
theorem posOut (jy ju : Nat) (hjy : jy < 4) (hju : ju < 2) (g : ℕ → ℂ) (j : Nat) :
    Nat.testBit (toN (SExpr.evalF lkDefs 64 (cK jy ju g j) xorE)) 0
        = xor (Nat.testBit jy 0) (Nat.testBit ju 0)
      ∧ Nat.testBit (toN (SExpr.evalF lkDefs 64 (cK jy ju g j) xorE)) 1
        = Nat.testBit jy 1 := by
  rw [xorVal jy ju hjy hju g j]
  refine ⟨Nat.testBit_xor .., ?_⟩
  rw [Nat.testBit_xor, show Nat.testBit ju 1 = false from by interval_cases ju <;> decide]
  simp

theorem yVal (jy ju : Nat) (g : ℕ → ℂ) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 (cK jy ju g j) (SExpr.var "y")) = jy := by
  simp [cK, ctxAt, ctx2, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

/-- ★★★★★★ **THE `ensures` BASIS ASSIGNMENT IS THE `assumes` ONE WITH `CX(6,4)` APPLIED.** -/
theorem basis_rel (jy ju : Nat) (hjy : jy < 4) (hju : ju < 2) (g : ℕ → ℂ) (j i : Nat) :
    basisOf lkDefs 64 (cK jy ju g j) postW (fun _ => false) i
      = update (basisOf lkDefs 64 (cK jy ju g j) preW (fun _ => false)) 4
          (xor (basisOf lkDefs 64 (cK jy ju g j) preW (fun _ => false) 4)
               (basisOf lkDefs 64 (cK jy ju g j) preW (fun _ => false) 6)) i := by
  obtain ⟨hb0, hb1⟩ := posOut jy ju hjy hju g j
  simp only [preW, postW, update, wrapW_at, yVal, hb0, hb1]
  rcases Nat.lt_or_ge i 7 with h | h
  · interval_cases i <;> simp
  · have e0 : ¬ (i = 0) := by omega
    have e1 : ¬ (i = 1) := by omega
    have e4 : ¬ (i = 4) := by omega
    have e5 : ¬ (i = 5) := by omega
    have e6 : ¬ (i = 6) := by omega
    simp [e0, e1, e4, e5, e6]

/-- ★★★★★★★ **THE `ensures` STATE IS `CX(ctlW, posBase)` APPLIED TO THE `assumes` STATE.** -/
theorem outVec_is_cnot (jy ju : Nat) (hjy : jy < 4) (hju : ju < 2) (g : ℕ → ℂ) :
    outVec jy ju g = uc_eval (BaseUCom.CNOT 6 4 : BaseUCom 10) * inVec jy ju g := by
  rw [inVec_nf, outVec_nf, mul_map_sum]
  refine congrArg List.sum (List.map_congr_left (fun j _ => ?_))
  rw [f_to_vec_CNOT_proved 10 6 4 _ (by norm_num) (by norm_num) (by norm_num)]
  exact congrArg _ (f_to_vec_congr 10 _ _ (fun i _ => basis_rel jy ju hjy hju g j i))


/-! ## §I ★★★★★★★ THE ROW -/

theorem proj_false_map (w : Nat) (hw : w < 10) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat), (∀ j ∈ l, F j w = false) →
      BaseUCom.proj w 10 false * ((l.map (fun j => a j • f_to_vec 10 (F j))).sum)
        = (l.map (fun j => a j • f_to_vec 10 (F j))).sum
  | [],     _ => by simp
  | j :: t, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [proj_false_on_f_to_vec 10 w hw (F j), h j (by simp),
        proj_false_map w hw a F t (fun i hi => h i (by simp [hi]))]
      simp

theorem preAt_false (jy ju : Nat) (g : ℕ → ℂ) (j w : Nat)
    (h0 : w ≠ 0) (h1 : w ≠ 1) (h4 : w ≠ 4) (h5 : w ≠ 5) (h6 : w ≠ 6) :
    basisOf lkDefs 64 (cK jy ju g j) preW (fun _ => false) w = false := by
  rw [preW, wrapW_at]
  simp [h0, h1, h4, h5, h6]

/-- ★★★★★ **THE `assumes` STATE IS CLEAN ON THE ANCILLA AND RECORD BANDS** — the hypothesis
    `seg_run` needs, at every wire it needs it. -/
theorem inVec_supp (jy ju : Nat) (g : ℕ → ℂ) (w : Nat) (hw : w < 10)
    (h0 : w ≠ 0) (h1 : w ≠ 1) (h4 : w ≠ 4) (h5 : w ≠ 5) (h6 : w ≠ 6) :
    BaseUCom.proj w 10 false * inVec jy ju g = inVec jy ju g := by
  rw [inVec_nf]
  exact proj_false_map w hw _ _ _ (fun j _ => preAt_false jy ju g j w h0 h1 h4 h5 h6)

/-- ★★★★★★★ **THE RESIDUAL IS DISCHARGED.** -/
theorem lkSegResidual_holds : lkSegResidual := by
  unfold lkSegResidual
  intro jy hjy ju hju g
  rw [segCom_pin,
    seg_run (inVec jy ju g)
      (inVec_supp jy ju g 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (inVec_supp jy ju g 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (inVec_supp jy ju g 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (inVec_supp jy ju g 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (inVec_supp jy ju g 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)),
    outVec_is_cnot jy ju hjy hju g]

/-- ★★★★★★★ **THE ROW.**  `specTriple` at the block's own `Req`, the file's own `DefEnv`, the
    separated `d = 2` point, and the REAL lowering `lkSegC` — with NO hypothesis. -/
theorem unaryQROMSegCoh_row_at_d2 : specTriple lkSegReq lkDefs 64 ctx2 10 lkSegC :=
  lkSeg_row_at_d2_of_residual lkSegResidual_holds

#print axioms vU_basis
#print axioms bodyM_basis
#print axioms branch0
#print axioms branch1
#print axioms recC1
#print axioms recC2
#print axioms recC3
#print axioms recC4
#print axioms recC5
#print axioms bodyCom_pure
#print axioms block_run
#print axioms X_CNOT
#print axioms X_CCX
#print axioms X_X
#print axioms PR_X
#print axioms PR_CNOT
#print axioms PR_CCX
#print axioms xConj_pureV
#print axioms segCom_pin
#print axioms innerCom_pure
#print axioms inner_run
#print axioms X_vU
#print axioms seg_run
#print axioms toVec_sumBasis
#print axioms inVec_nf
#print axioms outVec_nf
#print axioms wrapW_at
#print axioms xorVal
#print axioms posOut
#print axioms basis_rel
#print axioms outVec_is_cnot
#print axioms proj_false_map
#print axioms inVec_supp
#print axioms lkSegResidual_holds
#print axioms unaryQROMSegCoh_row_at_d2


/-! ## ★ AND THE SIBLING ROW FALLS OUT — `unaryQROMCoh` NEEDS NO FURTHER CIRCUIT WORK

`unaryQROMCoh`'s gadget body is a single call to `unaryQROMSegCoh` at `u = 1`, so
`CohD2.lkCohResidual_of_lkSegResidual` turns the residual just discharged into that row's own.
⚠ Same naming discipline as above: `ctx2` pins `d = 2`, so this is `_row_at_d2`, NOT `_correct`. -/

theorem unaryQROMCoh_row_at_d2 :
    specTriple lkCohReq lkDefs 64 ctx2 10 lkSegC :=
  FormalRV.Examples.Lookup.CohD2.lkCoh_row_at_d2_of_lkSeg_residual lkSegResidual_holds

#print axioms unaryQROMCoh_row_at_d2

end FormalRV.Examples.Lookup.SegCohD2Run
