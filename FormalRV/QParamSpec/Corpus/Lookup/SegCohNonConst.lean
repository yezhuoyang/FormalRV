/-
  **`block_run` AND `segChan_run` AT `L0 ≠ L1` — THE NON-CONSTANT-TABLE CORE.**

  `SegCohGeneric.block_run_g` hardcodes its conclusion to `uc_eval (BaseUCom.CNOT ct tg)`: the net
  data unitary of one measure-uncompute block AT A CONSTANT TABLE, where the two recursive
  sub-calls of a level differ only in their `base` argument and hence elaborate to the SAME gate
  sequence.  This file removes that restriction.

  §1  `CtlOp` / `Blind` / `Fixes` — the abstract interface a sub-block's net operator satisfies.
  §2  `vUgen` / `vUgen_basis` — the measure-uncompute prefix at TWO DIFFERENT sub-operators.
  §3  `branch0gen` / `branch1gen` / `recC1gen`–`recC4gen` and `block_run_gen`.
  §4  `wordMap`, `segChanG`, `XCov_segChanG`, `segChan_run_gen` — the depth induction.
  §5  the CONTROL: a non-constant table, where the net operator is provably NOT any `CNOT ct tg`.
  §6  `SegCohGeneric.block_run_g` and `SegCohGeneric.segChan_run` RE-DERIVED from the general form.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohGeneric
import FormalRV.QParamSpec.Corpus.Lookup.LookupD1Run

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.SegCohNonConst

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.ListDriver
open FormalRV.QParamSpec.CorpusLookup.ListDriverLane
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §1 THE INTERFACE -/

/-- `L` is an `an`-CONTROLLED data operator with body `δ`: on a basis state it does nothing when
    wire `an` is clear and applies `δ` when it is set.  This is exactly the shape a depth-`d`
    lookup sub-block's net operator has — at `d = 0` it is a fold of `CX (an, p)` over the set
    bits of ONE table word, so two sub-calls with different word bases give different `δ`. -/
def CtlOp (dim an : Nat) (L : Square dim) (δ : BasisFn → BasisFn) : Prop :=
  ∀ f : BasisFn, L * f_to_vec dim f = f_to_vec dim (cond (f an) (δ f) f)

/-- `δ` neither READS nor WRITES wire `w`. -/
def Blind (δ : BasisFn → BasisFn) (w : Nat) : Prop :=
  ∀ (f : BasisFn) (x : Bool), δ (update f w x) = update (δ f) w x

/-- `δ` does not WRITE wire `w` (it may read it). -/
def Fixes (δ : BasisFn → BasisFn) (w : Nat) : Prop :=
  ∀ f : BasisFn, δ f w = f w

theorem Blind.toFixes {δ : BasisFn → BasisFn} {w : Nat} (h : Blind δ w) : Fixes δ w := by
  intro f
  have h1 := h f (f w)
  rw [update_self] at h1
  rw [h1, update_eq]

/-! ## §2 THE MEASURE-UNCOMPUTE PREFIX AT TWO DIFFERENT SUB-OPERATORS -/

/-- `CCX ct ad an ; L0 ; CX ct an ; L1 ; CX ct an`.
    `SegCohGeneric.vUg dim an ct ad tg = vUgen dim an ct ad (CX an tg) (CX an tg)` (§6). -/
noncomputable def vUgen (dim an ct ad : Nat) (L0 L1 : Square dim) : Square dim :=
  uc_eval (BaseUCom.CNOT ct an : BaseUCom dim) *
    (L1 * (uc_eval (BaseUCom.CNOT ct an : BaseUCom dim) *
      (L0 * uc_eval (BaseUCom.CCX ct ad an : BaseUCom dim))))

/-- ★★★★★★ **THE NET DATA MAP OF ONE LEVEL: AN ADDRESS-SELECTED WRITE.**
    `ct` gates the whole thing; `ad` chooses which of the two sub-bodies fires.  At a CONSTANT
    table `δ0 = δ1` and this collapses to `CNOT ct tg`; at a non-constant table it does not (§5). -/
def qFun (ct ad : Nat) (δ0 δ1 : BasisFn → BasisFn) (f : BasisFn) : BasisFn :=
  cond (f ct) (cond (f ad) (δ0 f) (δ1 f)) f

theorem qFun_fixes (ct ad w : Nat) (δ0 δ1 : BasisFn → BasisFn)
    (h0 : Fixes δ0 w) (h1 : Fixes δ1 w) : Fixes (qFun ct ad δ0 δ1) w := by
  intro f
  unfold qFun
  cases hc : f ct
  · rfl
  · cases ha : f ad
    · exact h1 f
    · exact h0 f

/-- one application of an `an`-controlled operator to a basis state whose `an` bit is `x`. -/
theorem ctl_step (dim an : Nat) (L : Square dim) (δ : BasisFn → BasisFn)
    (hL : CtlOp dim an L δ) (hb : Blind δ an) (f : BasisFn) (x : Bool) :
    L * f_to_vec dim (update f an x) = f_to_vec dim (update (cond x (δ f) f) an x) := by
  rw [hL (update f an x), update_eq]
  cases x with
  | false =>
      show f_to_vec dim (update f an false) = f_to_vec dim (update f an false)
      rfl
  | true =>
      show f_to_vec dim (δ (update f an true)) = f_to_vec dim (update (δ f) an true)
      rw [hb f true]

/-- ★★★★★★ **THE BASIS ACTION OF THE PREFIX, AT `L0 ≠ L1`.**
    ⚠ NO involutivity of `L0`/`L1` and NO `L0 * L1 = L1 * L0` is used — see §6's closing note. -/
theorem vUgen_basis (dim an ct ad : Nat) (L0 L1 : Square dim) (δ0 δ1 : BasisFn → BasisFn)
    (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hL0 : CtlOp dim an L0 δ0) (hL1 : CtlOp dim an L1 δ1)
    (hb0 : Blind δ0 an) (hb1 : Blind δ1 an)
    (hc0 : Fixes δ0 ct) (hc1 : Fixes δ1 ct)
    (f : BasisFn) (hf : f an = false) :
    vUgen dim an ct ad L0 L1 * f_to_vec dim f
      = f_to_vec dim (update (qFun ct ad δ0 δ1 f) an (f ct && f ad)) := by
  have hfx0 : Fixes δ0 an := hb0.toFixes
  have hfx1 : Fixes δ1 an := hb1.toFixes
  -- `g0`, the state after `CCX ; L0`, read off at `an` and at `ct`
  have hg0an : (cond (f ct && f ad) (δ0 f) f) an = false := by
    cases h : (f ct && f ad)
    · exact hf
    · exact (hfx0 f).trans hf
  have hg0ct : (cond (f ct && f ad) (δ0 f) f) ct = f ct := by
    cases h : (f ct && f ad)
    · rfl
    · exact hc0 f
  have hg1ct : (cond (xor (f ct && f ad) (f ct))
        (δ1 (cond (f ct && f ad) (δ0 f) f)) (cond (f ct && f ad) (δ0 f) f)) ct = f ct := by
    cases h : (xor (f ct && f ad) (f ct))
    · exact hg0ct
    · exact (hc1 _).trans hg0ct
  -- the composite basis map IS `qFun`, and the `an` bookkeeping returns to `f ct && f ad`
  have hfin : update (cond (xor (f ct && f ad) (f ct))
        (δ1 (cond (f ct && f ad) (δ0 f) f)) (cond (f ct && f ad) (δ0 f) f))
        an (xor (xor (f ct && f ad) (f ct)) (f ct))
      = update (qFun ct ad δ0 δ1 f) an (f ct && f ad) := by
    unfold qFun
    cases hcv : f ct <;> cases hav : f ad <;> rfl
  simp only [vUgen, Matrix.mul_assoc]
  rw [f_to_vec_CCX dim ct ad an f hct had han h1 h2 h3, hf, Bool.false_xor,
    ctl_step dim an L0 δ0 hL0 hb0 f (f ct && f ad),
    f_to_vec_CNOT_proved dim ct an _ hct han h2,
    update_eq, update_neq _ _ _ _ h2, hg0ct, update_idem,
    ctl_step dim an L1 δ1 hL1 hb1 _ (xor (f ct && f ad) (f ct)),
    f_to_vec_CNOT_proved dim ct an _ hct han h2,
    update_eq, update_neq _ _ _ _ h2, hg1ct, update_idem, hfin]

/-! ## §3 THE BLOCK, GENERALISED -/

/-- `Q` realises the basis map `q`. -/
def BasisOp (dim : Nat) (Q : Square dim) (q : BasisFn → BasisFn) : Prop :=
  ∀ f : BasisFn, Q * f_to_vec dim f = f_to_vec dim (q f)

section Block

variable (dim an ct ad r : Nat) (L0 L1 Q : Square dim) (δ0 δ1 : BasisFn → BasisFn)

theorem branch0gen
    (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hL0 : CtlOp dim an L0 δ0) (hL1 : CtlOp dim an L1 δ1)
    (hb0 : Blind δ0 an) (hb1 : Blind δ1 an)
    (hc0 : Fixes δ0 ct) (hc1 : Fixes δ1 ct)
    (hQ : BasisOp dim Q (qFun ct ad δ0 δ1)) :
    BaseUCom.proj an dim false
        * (uc_eval (BaseUCom.H an : BaseUCom dim)
            * (vUgen dim an ct ad L0 L1 * BaseUCom.proj an dim false))
      = SegCohD2Run.hh • (Q * BaseUCom.proj an dim false) := by
  have hqan : Fixes (qFun ct ad δ0 δ1) an := qFun_fixes ct ad an δ0 δ1 hb0.toFixes hb1.toFixes
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vUgen_basis dim an ct ad L0 L1 δ0 δ1 han hct had h1 h2 h3 hL0 hL1 hb0 hb1 hc0 hc1 f hfa,
        f_to_vec_H_uc_eval dim an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hQ f]
      rw [update_eq, update_idem, update_idem]
      rw [proj_false_on_f_to_vec dim an han (update (qFun ct ad δ0 δ1 f) an false),
        proj_false_on_f_to_vec dim an han (update (qFun ct ad δ0 δ1 f) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, add_zero]
      rw [show update (qFun ct ad δ0 δ1 f) an false = qFun ct ad δ0 δ1 f from by
          rw [show (false : Bool) = (qFun ct ad δ0 δ1 f) an from by rw [hqan f, hfa], update_self]]
      rfl

theorem branch1gen
    (han : an < dim) (hct : ct < dim) (had : ad < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hL0 : CtlOp dim an L0 δ0) (hL1 : CtlOp dim an L1 δ1)
    (hb0 : Blind δ0 an) (hb1 : Blind δ1 an)
    (hc0 : Fixes δ0 ct) (hc1 : Fixes δ1 ct)
    (hd0 : Fixes δ0 ad) (hd1 : Fixes δ1 ad)
    (hQ : BasisOp dim Q (qFun ct ad δ0 δ1)) :
    BaseUCom.proj an dim true
        * (uc_eval (BaseUCom.H an : BaseUCom dim)
            * (vUgen dim an ct ad L0 L1 * BaseUCom.proj an dim false))
      = SegCohD2Run.hh • (bodyMg dim an ct ad * (Q * BaseUCom.proj an dim false)) := by
  have hqan : Fixes (qFun ct ad δ0 δ1) an := qFun_fixes ct ad an δ0 δ1 hb0.toFixes hb1.toFixes
  have hqct : Fixes (qFun ct ad δ0 δ1) ct := qFun_fixes ct ad ct δ0 δ1 hc0 hc1
  have hqad : Fixes (qFun ct ad δ0 δ1) ad := qFun_fixes ct ad ad δ0 δ1 hd0 hd1
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vUgen_basis dim an ct ad L0 L1 δ0 δ1 han hct had h1 h2 h3 hL0 hL1 hb0 hb1 hc0 hc1 f hfa,
        f_to_vec_H_uc_eval dim an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hQ f]
      rw [update_eq, update_idem, update_idem]
      rw [proj_true_on_f_to_vec dim an han (update (qFun ct ad δ0 δ1 f) an false),
        proj_true_on_f_to_vec dim an han (update (qFun ct ad δ0 δ1 f) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, zero_add]
      rw [bodyMg_basis dim an ct ad han hct had h1 (qFun ct ad δ0 δ1 f)]
      rw [hqct f, hqad f, hqan f, hfa]
      simp only [Bool.not_false]
      rw [smul_smul]
      congr 1
      show _ = ((Real.sqrt 2 : ℂ) / 2) * _
      ring

theorem recC3gen (hr : r < dim) (hQ : BasisOp dim Q (qFun ct ad δ0 δ1))
    (hr0 : Fixes δ0 r) (hr1 : Fixes δ1 r) :
    BaseUCom.proj r dim false * (Q * BaseUCom.proj r dim false)
      = Q * BaseUCom.proj r dim false := by
  have hqr : Fixes (qFun ct ad δ0 δ1) r := qFun_fixes ct ad r δ0 δ1 hr0 hr1
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [hQ f, proj_false_on_f_to_vec dim r hr, hqr f, hfr]
      simp

theorem recC4gen (hr : r < dim) (hQ : BasisOp dim Q (qFun ct ad δ0 δ1))
    (hr0 : Fixes δ0 r) (hr1 : Fixes δ1 r) :
    BaseUCom.proj r dim true * (Q * BaseUCom.proj r dim false) = 0 := by
  have hqr : Fixes (qFun ct ad δ0 δ1) r := qFun_fixes ct ad r δ0 δ1 hr0 hr1
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [hQ f, proj_true_on_f_to_vec dim r hr, hqr f, hfr]
      simp

theorem recC1gen (han : an < dim) (hct : ct < dim) (had : ad < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (hra : r ≠ an)
    (hQ : BasisOp dim Q (qFun ct ad δ0 δ1)) (hr0 : Fixes δ0 r) (hr1 : Fixes δ1 r) :
    BaseUCom.proj r dim true
        * (uc_eval (BaseUCom.X r : BaseUCom dim)
            * (bodyMg dim an ct ad * (Q * BaseUCom.proj r dim false)))
      = uc_eval (BaseUCom.X r : BaseUCom dim)
          * (bodyMg dim an ct ad * (Q * BaseUCom.proj r dim false)) := by
  have hqr : Fixes (qFun ct ad δ0 δ1) r := qFun_fixes ct ad r δ0 δ1 hr0 hr1
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (qFun ct ad δ0 δ1 f) an (!(qFun ct ad δ0 δ1 f) an)) r = false := by
        rw [update_neq _ _ _ _ hra, hqr f, hfr]
      rw [hQ f, bodyMg_basis dim an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval dim r hr, proj_true_on_f_to_vec dim r hr, update_eq, hg]
      simp

theorem recC2gen (han : an < dim) (hct : ct < dim) (had : ad < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (hra : r ≠ an)
    (hQ : BasisOp dim Q (qFun ct ad δ0 δ1)) (hr0 : Fixes δ0 r) (hr1 : Fixes δ1 r) :
    BaseUCom.proj r dim false
        * (uc_eval (BaseUCom.X r : BaseUCom dim)
            * (bodyMg dim an ct ad * (Q * BaseUCom.proj r dim false))) = 0 := by
  have hqr : Fixes (qFun ct ad δ0 δ1) r := qFun_fixes ct ad r δ0 δ1 hr0 hr1
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec dim r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (qFun ct ad δ0 δ1 f) an (!(qFun ct ad δ0 δ1 f) an)) r = false := by
        rw [update_neq _ _ _ _ hra, hqr f, hfr]
      rw [hQ f, bodyMg_basis dim an ct ad han hct had h1, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval dim r hr, proj_false_on_f_to_vec dim r hr, update_eq, hg]
      simp

/-- ★★★★★★★ **THE PER-LEVEL LEMMA AT `L0 ≠ L1`.**  `SegCohGeneric.block_run_g` is the special
    case `L0 = L1 = CX(an,tg)`, `Q = CX(ct,tg)` (§6). -/
theorem block_run_gen
    (han : an < dim) (hct : ct < dim) (had : ad < dim) (hr : r < dim)
    (h1 : ct ≠ ad) (h2 : ct ≠ an) (h3 : ad ≠ an)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad)
    (hL0 : CtlOp dim an L0 δ0) (hL1 : CtlOp dim an L1 δ1)
    (hb0 : Blind δ0 an) (hb1 : Blind δ1 an)
    (hc0 : Fixes δ0 ct) (hc1 : Fixes δ1 ct)
    (hd0 : Fixes δ0 ad) (hd1 : Fixes δ1 ad)
    (hr0 : Fixes δ0 r) (hr1 : Fixes δ1 r)
    (hQ : BasisOp dim Q (qFun ct ad δ0 δ1))
    (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (hva : BaseUCom.proj an dim false * v = v)
    (hvr : BaseUCom.proj r dim false * v = v) :
    c_eval (blockComg dim an ct ad r)
        ((vUgen dim an ct ad L0 L1 * v) * (vUgen dim an ct ad L0 L1 * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((Q * v) * (Q * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom dim) * (Q * v))
            * (uc_eval (BaseUCom.X r : BaseUCom dim) * (Q * v))ᴴ) := by
  have hP0 : BaseUCom.proj an dim false
      * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUgen dim an ct ad L0 L1 * v))
        = SegCohD2Run.hh • (Q * v) := by
    have h := congrArg (fun M : Square dim => M * v)
      (branch0gen dim an ct ad L0 L1 Q δ0 δ1 han hct had h1 h2 h3 hL0 hL1 hb0 hb1 hc0 hc1 hQ)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hP1 : BaseUCom.proj an dim true
      * (uc_eval (BaseUCom.H an : BaseUCom dim) * (vUgen dim an ct ad L0 L1 * v))
        = SegCohD2Run.hh • (bodyMg dim an ct ad * (Q * v)) := by
    have h := congrArg (fun M : Square dim => M * v)
      (branch1gen dim an ct ad L0 L1 Q δ0 δ1 han hct had h1 h2 h3 hL0 hL1 hb0 hb1 hc0 hc1
        hd0 hd1 hQ)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hQ0 : BaseUCom.proj r dim false * (Q * v) = Q * v := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC3gen dim ct ad r Q δ0 δ1 hr hQ hr0 hr1)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hQ1 : BaseUCom.proj r dim true * (Q * v) = 0 := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC4gen dim ct ad r Q δ0 δ1 hr hQ hr0 hr1)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hR1 : BaseUCom.proj r dim true
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (bodyMg dim an ct ad * (Q * v)))
        = uc_eval (BaseUCom.X r : BaseUCom dim) * (bodyMg dim an ct ad * (Q * v)) := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC1gen dim an ct ad r Q δ0 δ1 han hct had hr h1 hra hQ hr0 hr1)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hR0 : BaseUCom.proj r dim false
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (bodyMg dim an ct ad * (Q * v))) = 0 := by
    have h := congrArg (fun M : Square dim => M * v)
      (recC2gen dim an ct ad r Q δ0 δ1 han hct had hr h1 hra hQ hr0 hr1)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hbody : bodyMg dim an ct ad
      * (uc_eval (BaseUCom.X r : BaseUCom dim) * (bodyMg dim an ct ad * (Q * v)))
        = uc_eval (BaseUCom.X r : BaseUCom dim) * (Q * v) := by
    have h := congrArg (fun M : Square dim => M * (Q * v))
      (recC5g dim an ct ad r han hct had hr h1 h2 h3 hra hrc hrd)
    simpa only [Matrix.mul_assoc] using h
  show c_eval (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (bodyComg dim an ct ad) Com.cskip))
      (c_eval (Com.embedU (BaseUCom.H an))
        ((vUgen dim an ct ad L0 L1 * v) * (vUgen dim an ct ad L0 L1 * v)ᴴ)) = _
  rw [cEval_embedU_pureg, FormalRV.Framework.BaseCom.c_eval_useq]
  rw [cEvalMeasPure1g dim an, hP0, hP1, cEval_embedU_pureg,
    FormalRV.Framework.BaseCom.c_eval_skip, Matrix.mul_smul]
  rw [cEvalMeasPure2g dim r]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    hR1, hQ1, hR0, hQ0]
  simp only [smul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [FormalRV.Framework.BaseCom.c_eval_skip, bodyComg_pure, Matrix.mul_smul, hbody]
  rw [outerSmulg, outerSmulg, SegCohD2Run.hh_star, SegCohD2Run.hh_sq, add_comm]

end Block

#print axioms vUgen_basis
#print axioms branch0gen
#print axioms branch1gen
#print axioms recC1gen
#print axioms recC2gen
#print axioms recC3gen
#print axioms recC4gen
#print axioms block_run_gen

/-! ## §4 THE DEPTH RECURSION AT AN ARBITRARY TABLE -/

/-- ★★★★★ **THE DEPTH-`d` UNCONTROLLED DATA MAP.**  The address wires `addrB + (d-1) … addrB`
    select one word out of `2^d`, starting at word base `wb`; `word wb` is the leaf's write.
    At a CONSTANT table `word` is independent of `wb` and this is constant in `wb` too. -/
def wordMap (addrB : Nat) (word : Nat → BasisFn → BasisFn) : Nat → Nat → BasisFn → BasisFn
  | 0,     wb, f => word wb f
  | d + 1, wb, f =>
      cond (f (addrB + d)) (wordMap addrB word d (wb + 2 ^ d) f) (wordMap addrB word d wb f)

theorem wordMap_zero (addrB : Nat) (word : Nat → BasisFn → BasisFn) (wb : Nat) (f : BasisFn) :
    wordMap addrB word 0 wb f = word wb f := rfl

theorem wordMap_succ (addrB : Nat) (word : Nat → BasisFn → BasisFn) (d wb : Nat) (f : BasisFn) :
    wordMap addrB word (d + 1) wb f
      = cond (f (addrB + d)) (wordMap addrB word d (wb + 2 ^ d) f)
          (wordMap addrB word d wb f) := rfl

theorem wordMap_fixes (addrB : Nat) (word : Nat → BasisFn → BasisFn) (S : Nat → Prop)
    (hword : ∀ wb w, S w → Blind (word wb) w) :
    ∀ (e wb w : Nat), S w → Fixes (wordMap addrB word e wb) w
  | 0,     wb, w, hS => (hword wb w hS).toFixes
  | e + 1, wb, w, hS => by
      intro f
      rw [wordMap_succ]
      cases f (addrB + e)
      · exact wordMap_fixes addrB word S hword e wb w hS f
      · exact wordMap_fixes addrB word S hword e (wb + 2 ^ e) w hS f

theorem wordMap_blind (addrB : Nat) (word : Nat → BasisFn → BasisFn) (S : Nat → Prop)
    (hword : ∀ wb w, S w → Blind (word wb) w) :
    ∀ (e wb w : Nat), S w → (∀ j, j < e → w ≠ addrB + j) →
      Blind (wordMap addrB word e wb) w
  | 0,     wb, w, hS, _ => hword wb w hS
  | e + 1, wb, w, hS, hne => by
      intro f x
      have hax : (update f w x) (addrB + e) = f (addrB + e) :=
        update_neq f w (addrB + e) x (Ne.symm (hne e (Nat.lt_succ_self e)))
      rw [wordMap_succ, wordMap_succ, hax]
      cases f (addrB + e)
      · exact wordMap_blind addrB word S hword e wb w hS
          (fun j hj => hne j (Nat.lt_succ_of_lt hj)) f x
      · exact wordMap_blind addrB word S hword e (wb + 2 ^ e) w hS
          (fun j hj => hne j (Nat.lt_succ_of_lt hj)) f x

/-- ★★★★★★ **THE DEPTH-`d` CHANNEL WITH AN ABSTRACT LEAF.**  `SegCohGeneric.segChan` is the case
    `leaf ct _ = Com.embedU (BaseUCom.CNOT ct tg)` (§6).  The extra index `wb` is the WORD BASE:
    the first sub-call handles the `ad = 1` half (`wb + 2^d`), the second the `ad = 0` half. -/
noncomputable def segChanG (dim addrB ancB : Nat) (leaf : Nat → Nat → BaseCom dim)
    : Nat → Nat → Nat → Nat → BaseCom dim
  | 0,     ct, _,  wb => leaf ct wb
  | d + 1, ct, cb, wb =>
      Com.useq (Com.embedU (BaseUCom.CCX ct (addrB + d) (ancB + d)))
        (Com.useq (segChanG dim addrB ancB leaf d (ancB + d) cb (wb + 2 ^ d))
          (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
            (Com.useq (segChanG dim addrB ancB leaf d (ancB + d) (cb + 2 ^ d - 1) wb)
              (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
                (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2))))))

theorem segChanG_zero (dim addrB ancB : Nat) (leaf : Nat → Nat → BaseCom dim) (ct cb wb : Nat) :
    segChanG dim addrB ancB leaf 0 ct cb wb = leaf ct wb := rfl

theorem segChanG_succ (dim addrB ancB : Nat) (leaf : Nat → Nat → BaseCom dim) (d ct cb wb : Nat) :
    segChanG dim addrB ancB leaf (d + 1) ct cb wb
      = Com.useq (Com.embedU (BaseUCom.CCX ct (addrB + d) (ancB + d)))
          (Com.useq (segChanG dim addrB ancB leaf d (ancB + d) cb (wb + 2 ^ d))
            (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
              (Com.useq (segChanG dim addrB ancB leaf d (ancB + d) (cb + 2 ^ d - 1) wb)
                (Com.useq (Com.embedU (BaseUCom.CNOT ct (ancB + d)))
                  (blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2)))))) := rfl

section Depth

variable (dim addrB ancB : Nat) (leaf : Nat → Nat → BaseCom dim)
  (word : Nat → BasisFn → BasisFn) (Qop : Nat → Nat → Nat → Square dim) (S : Nat → Prop)

/-- a record wire of another sub-block is invisible to this one — at ANY table. -/
theorem XCov_segChanG
    (hleafXCov : ∀ w ct' wb', w < dim → S w → ct' < dim → S ct' → w ≠ ct' →
        XCov dim w (leaf ct' wb'))
    (d : Nat) :
    ∀ (ct cb wb w : Nat),
      addrB + d ≤ ancB → ancB + d < dim → ancB + d ≤ ct → ct < dim →
      ct < cb → cb + 2 ^ d ≤ dim + 1 →
      S ct → (∀ j, j < d → S (ancB + j)) →
      w < dim → ct < w → S w → w ∉ recBand cb d →
      XCov dim w (segChanG dim addrB ancB leaf d ct cb wb) := by
  induction d with
  | zero =>
      intro ct cb wb w _ _ _ hct _ _ hSc _ hw hcw hS _
      rw [segChanG_zero]
      exact hleafXCov w ct wb hw hS hct hSc (by omega)
  | succ d ih =>
      intro ct cb wb w hA hB hC hct hRc hRd hSc hSanc hw hcw hS hnr
      have hSanD : S (ancB + d) := hSanc d (Nat.lt_succ_self d)
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hpp : (2 : Nat) ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      have hanlt : ancB + d < dim := by omega
      have hadlt : addrB + d < dim := by omega
      have hn1 : w ∉ recBand cb d := by
        intro hmem
        exact hnr (by rw [recBand_succ]; exact List.mem_append_left _ (List.mem_append_left _ hmem))
      have hn2 : w ∉ recBand (cb + 2 ^ d - 1) d := by
        intro hmem
        exact hnr (by
          rw [recBand_succ]; exact List.mem_append_left _ (List.mem_append_right _ hmem))
      have hnr2 : w ≠ cb + 2 ^ (d + 1) - 2 := by
        intro heq
        exact hnr (by rw [recBand_succ, heq]; exact List.mem_append_right _ (by simp))
      rw [segChanG_succ]
      refine XCov_useq dim w _ _
        (XCov_CCX dim w ct (addrB + d) (ancB + d) hw hct hadlt hanlt
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
      refine XCov_useq dim w _ _
        (ih (ancB + d) cb (wb + 2 ^ d) w (by omega) hanlt (by omega) hanlt
          (by omega) (by omega) hSanD (fun j hj => hSanc j (by omega))
          hw (by omega) hS hn1) ?_
      refine XCov_useq dim w _ _
        (XCov_CNOT dim w ct (ancB + d) hw hct hanlt (by omega) (by omega) (by omega)) ?_
      refine XCov_useq dim w _ _
        (ih (ancB + d) (cb + 2 ^ d - 1) wb w (by omega) hanlt (by omega) hanlt
          (by omega) (by omega) hSanD (fun j hj => hSanc j (by omega))
          hw (by omega) hS hn2) ?_
      refine XCov_useq dim w _ _
        (XCov_CNOT dim w ct (ancB + d) hw hct hanlt (by omega) (by omega) (by omega)) ?_
      exact XCov_blockComg dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2) w
        hw hct hadlt (by omega) (by omega) (by omega) (by omega) hnr2

/-- ★★★★★★★ **THE DEPTH INDUCTION AT `L0 ≠ L1`.**  `SegCohGeneric.segChan_run` is the case
    `word wb f = update f tg (!f tg)` (independent of `wb`) — see §6. -/
theorem segChan_run_gen
    (hword : ∀ wb w, S w → Blind (word wb) w)
    (hleafPure : ∀ (ct' wb' : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
        c_eval (leaf ct' wb') (x * xᴴ) = (Qop 0 ct' wb' * x) * (Qop 0 ct' wb' * x)ᴴ)
    (hleafXCov : ∀ w ct' wb', w < dim → S w → ct' < dim → S ct' → w ≠ ct' →
        XCov dim w (leaf ct' wb'))
    (d : Nat) :
    ∀ (ct cb wb : Nat) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      (∀ e ct' wb', e ≤ d → ancB ≤ ct' → ct' < dim → S ct' →
        CtlOp dim ct' (Qop e ct' wb') (wordMap addrB word e wb')) →
      addrB + d ≤ ancB → ancB + d < dim → ancB + d ≤ ct → ct < dim →
      ct < cb → cb + 2 ^ d ≤ dim + 1 →
      S ct → (∀ j, j < d → S (ancB + j)) → (∀ j, j < d → S (addrB + j)) →
      (∀ r ∈ recBand cb d, S r) →
      (∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v) →
      (∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) →
      c_eval (segChanG dim addrB ancB leaf d ct cb wb) (v * vᴴ)
        = mix dim (recBand cb d)
            (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • ((Qop d ct wb * v) * (Qop d ct wb * v)ᴴ)) := by
  induction d with
  | zero =>
      intro ct cb wb v _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [segChanG_zero, hleafPure, recBand_zero, mix_nil]
      norm_num
  | succ d ih =>
      intro ct cb wb v hQop hA hB hC hct hRc hRd hSc hSanc hSaddr hSrec hanc hrec
      have hQopLo : ∀ e ct' wb', e ≤ d → ancB ≤ ct' → ct' < dim → S ct' →
          CtlOp dim ct' (Qop e ct' wb') (wordMap addrB word e wb') :=
        fun e c w he hle hc hS => hQop e c w (by omega) hle hc hS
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
      -- the two sub-block bodies, and their blindness / fixing facts
      have hSanD : S (ancB + d) := hSanc d (Nat.lt_succ_self d)
      have hSadD : S (addrB + d) := hSaddr d (Nat.lt_succ_self d)
      have hbl : ∀ wb', Blind (wordMap addrB word d wb') (ancB + d) := by
        intro wb'
        exact wordMap_blind addrB word S hword d wb' (ancB + d) hSanD
          (fun j hj => by omega)
      have hfxC : ∀ wb', Fixes (wordMap addrB word d wb') ct :=
        fun wb' => wordMap_fixes addrB word S hword d wb' ct hSc
      have hfxA : ∀ wb', Fixes (wordMap addrB word d wb') (addrB + d) :=
        fun wb' => wordMap_fixes addrB word S hword d wb' (addrB + d) hSadD
      have hfxR : ∀ wb', Fixes (wordMap addrB word d wb') (cb + 2 ^ (d + 1) - 2) :=
        fun wb' => wordMap_fixes addrB word S hword d wb' _ (hSrec _ hmemr)
      have hQlevel : BasisOp dim (Qop (d + 1) ct wb)
          (qFun ct (addrB + d) (wordMap addrB word d (wb + 2 ^ d)) (wordMap addrB word d wb)) := by
        intro f; exact hQop (d + 1) ct wb (le_refl _) (by omega) hct hSc f
      -- the five intermediate vectors
      obtain ⟨v1, hv1⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CCX ct (addrB + d) (ancB + d) : BaseUCom dim) * v := ⟨_, rfl⟩
      obtain ⟨v2, hv2⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = Qop d (ancB + d) (wb + 2 ^ d) * v1 := ⟨_, rfl⟩
      obtain ⟨v3, hv3⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim) * v2 := ⟨_, rfl⟩
      obtain ⟨v4, hv4⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = Qop d (ancB + d) wb * v3 := ⟨_, rfl⟩
      obtain ⟨v5, hv5⟩ : ∃ x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ,
          x = uc_eval (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim) * v4 := ⟨_, rfl⟩
      have hv5eq : v5 = vUgen dim (ancB + d) ct (addrB + d)
          (Qop d (ancB + d) (wb + 2 ^ d)) (Qop d (ancB + d) wb) * v := by
        rw [hv5, hv4, hv3, hv2, hv1, vUgen]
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
      have hIH1 := ih (ancB + d) cb (wb + 2 ^ d) v1 hQopLo (by omega) hanlt (by omega) hanlt
        (by omega) (by omega) hSanD (fun j hj => hSanc j (by omega)) (fun j hj => hSaddr j (by omega))
        (fun r hr => hSrec r (hmem1 r hr)) hv1anc hv1rec
      rw [← hv2] at hIH1
      -- ★ the projector commutation past an ABSTRACT `Qop`: read off `CtlOp`
      have hPRQ : ∀ (e ct' wb' w : Nat), e ≤ d + 1 → ancB ≤ ct' → ct' < dim → S ct' →
          w < dim → S w → w ≠ ct' →
          BaseUCom.proj w dim false * Qop e ct' wb'
            = Qop e ct' wb' * BaseUCom.proj w dim false := by
        intro e ct' wb' w he hle hclt hSct' hwlt hSw hwc
        have hfx : Fixes (wordMap addrB word e wb') w :=
          wordMap_fixes addrB word S hword e wb' w hSw
        refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
        simp only [Matrix.mul_assoc]
        rw [hQop e ct' wb' he hle hclt hSct' f, proj_false_on_f_to_vec dim w hwlt f]
        have hval : (cond (f ct') (wordMap addrB word e wb' f) f) w = f w := by
          cases f ct'
          · rfl
          · exact hfx f
        rw [proj_false_on_f_to_vec dim w hwlt, hval]
        cases hfw : f w
        · simp only [if_neg (by simp : ¬((false : Bool) = true))]
          rw [hQop e ct' wb' he hle hclt hSct' f]
        · simp only [if_pos, Matrix.mul_zero]
      have hv3anc : ∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v3 = v3 := by
        intro j hj
        rw [hv3]
        refine suppPushg dim _ _ _
          (PR_CNOTg dim (ancB + j) ct (ancB + d) (by omega) hct hanlt (by omega) (by omega)) ?_
        rw [hv2]
        refine suppPushg dim _ _ _
          (hPRQ d (ancB + d) (wb + 2 ^ d) (ancB + j) (by omega) (by omega) hanlt hSanD
            (by omega) (hSanc j (by omega)) (by omega)) ?_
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
          (hPRQ d (ancB + d) (wb + 2 ^ d) r (by omega) (by omega) hanlt hSanD
            (by omega) (hSrec r (hmem2 r hr)) (by omega)) ?_
        rw [hv1]
        refine suppPushg dim _ _ _ ?_ (hrec r (hmem2 r hr))
        exact PR_CCXg dim r ct (addrB + d) (ancB + d)
          (by omega) hct hadlt hanlt (by omega) (by omega) (by omega) (by omega)
      have hIH2 := ih (ancB + d) (cb + 2 ^ d - 1) wb v3 hQopLo (by omega) hanlt (by omega) hanlt
        (by omega) (by omega) hSanD (fun j hj => hSanc j (by omega)) (fun j hj => hSaddr j (by omega))
        (fun r hr => hSrec r (hmem2 r hr)) hv3anc hv3rec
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
          XCov dim w (segChanG dim addrB ancB leaf d (ancB + d) (cb + 2 ^ d - 1) wb) := by
        intro w hw
        have hrb := recBand_bounds cb d w hw
        refine XCov_segChanG dim addrB ancB leaf S hleafXCov d (ancB + d) (cb + 2 ^ d - 1) wb w
          (by omega) hanlt (by omega) hanlt (by omega) (by omega) hSanD
          (fun j hj => hSanc j (by omega)) (by omega) (by omega)
          (hSrec w (hmem1 w hw)) ?_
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
      -- the level's own measure-uncompute block, at TWO DIFFERENT sub-operators
      have hblock := block_run_gen dim (ancB + d) ct (addrB + d) (cb + 2 ^ (d + 1) - 2)
        (Qop d (ancB + d) (wb + 2 ^ d)) (Qop d (ancB + d) wb) (Qop (d + 1) ct wb)
        (wordMap addrB word d (wb + 2 ^ d)) (wordMap addrB word d wb)
        hanlt hct hadlt hrrlt
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hQop d (ancB + d) (wb + 2 ^ d) (by omega) (by omega) hanlt hSanD)
        (hQop d (ancB + d) wb (by omega) (by omega) hanlt hSanD)
        (hbl _) (hbl _) (hfxC _) (hfxC _) (hfxA _) (hfxA _) (hfxR _) (hfxR _)
        hQlevel v (hanc d (by omega)) (hrec _ hmemr)
      -- the four push-through steps
      have hs2 : c_eval (Com.embedU (BaseUCom.CNOT ct (ancB + d) : BaseUCom dim))
            (mix dim (recBand cb d) (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • (v2 * v2ᴴ)))
          = mix dim (recBand cb d) (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • (v3 * v3ᴴ)) := by
        refine cEval_mix dim _ _ _ _ hcov1 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, cEval_embedU_pureg, ← hv3]
      have hs3 : c_eval (segChanG dim addrB ancB leaf d (ancB + d) (cb + 2 ^ d - 1) wb)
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
                  • ((Qop (d + 1) ct wb * v) * (Qop (d + 1) ct wb * v)ᴴ)))) := by
        refine cEval_mix dim _ _ _ _ hcovB1 ?_
        refine cEval_mix dim _ _ _ _ hcovB2 ?_
        rw [FormalRV.Framework.BaseCom.c_eval_smul, hv5eq, hblock,
          mix_cons, mix_nil, xConj_smul, xConj_pureVg, smul_add, smul_smul, smul_smul]
      have hK : ((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * ((2 : ℂ) ^ (2 ^ d - 1))⁻¹ * (2 : ℂ)⁻¹
          = ((2 : ℂ) ^ (2 ^ (d + 1) - 1))⁻¹ := by
        have hn : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + (2 ^ d - 1) + 1 := by omega
        rw [hn, pow_succ, pow_add, mul_inv, mul_inv]
      rw [segChanG_succ]
      simp only [FormalRV.Framework.BaseCom.c_eval_useq]
      rw [cEval_embedU_pureg, ← hv1, hIH1, hs2, hs3, hs4, hs5, hK,
        recBand_succ, mix_append, mix_append]

end Depth

#print axioms wordMap_fixes
#print axioms wordMap_blind
#print axioms XCov_segChanG
#print axioms segChan_run_gen

/-! ## §5 THE CONSTANT-TABLE DICTIONARY, AND THE CONTROL THAT THE GENERALISATION IS REAL -/

/-- the basis body of `CX(c, tg)`: flip `tg`.  A CONSTANT table's leaf. -/
def flipAt (tg : Nat) (f : BasisFn) : BasisFn := update f tg (!f tg)

theorem CtlOp_CNOT (dim c tg : Nat) (hc : c < dim) (htg : tg < dim) (hct : c ≠ tg) :
    CtlOp dim c (uc_eval (BaseUCom.CNOT c tg : BaseUCom dim)) (flipAt tg) := by
  intro f
  rw [f_to_vec_CNOT_proved dim c tg f hc htg hct]
  cases h : f c <;> simp [flipAt]

theorem Blind_flipAt (tg w : Nat) (h : w ≠ tg) : Blind (flipAt tg) w := by
  intro f x
  show update (update f w x) tg (!(update f w x) tg) = update (update f tg (!f tg)) w x
  rw [update_neq f w tg x (Ne.symm h)]
  exact update_comm f w tg x (!f tg) h

theorem BasisOp_CNOT (dim c tg ad : Nat) (hc : c < dim) (htg : tg < dim) (hct : c ≠ tg) :
    BasisOp dim (uc_eval (BaseUCom.CNOT c tg : BaseUCom dim))
      (qFun c ad (flipAt tg) (flipAt tg)) := by
  intro f
  rw [f_to_vec_CNOT_proved dim c tg f hc htg hct]
  unfold qFun
  cases h : f c
  · simp [flipAt]
  · cases h2 : f ad <;> simp [flipAt]

theorem wordMap_const (addrB tg : Nat) : ∀ (e wb : Nat) (f : BasisFn),
    wordMap addrB (fun _ => flipAt tg) e wb f = flipAt tg f
  | 0,     _,  _ => rfl
  | e + 1, wb, f => by
      rw [wordMap_succ]
      cases f (addrB + e)
      · exact wordMap_const addrB tg e wb f
      · exact wordMap_const addrB tg e (wb + 2 ^ e) f

/-- if two `flipAt`s agree on a state whose `a` bit is CLEAR, their targets agree. -/
theorem flipAt_eq_target (a b : Nat) (f : BasisFn) (hfa : f a = false)
    (h : flipAt a f = flipAt b f) : a = b := by
  by_contra hne
  have hx := congrFun h a
  rw [flipAt, flipAt, update_eq, update_neq f b a (!f b) hne, hfa] at hx
  exact absurd hx (by simp)

/-- the non-constant two-word table `T = [T₀, T₁]` as a leaf write map:
    word `0` writes `p0`, every later word writes `p1`. -/
def word2 (p0 p1 : Nat) : Nat → BasisFn → BasisFn
  | 0     => flipAt p0
  | _ + 1 => flipAt p1

theorem wordMap_word2 (addrB p0 p1 : Nat) (f : BasisFn) :
    wordMap addrB (word2 p0 p1) 1 0 f = cond (f addrB) (flipAt p1 f) (flipAt p0 f) := rfl

/-- ★★★★★★ **THE CONTROL: AT A NON-CONSTANT TABLE THE LEVEL'S NET MAP IS NOT *ANY* `CNOT`.**
    `qFun ct ad (flipAt tg) (flipAt tg)` is exactly the basis action of `CX(ct,tg)`
    (`BasisOp_CNOT`), so this says `block_run_gen`'s conclusion at `δ0 ≠ δ1` is provably OUTSIDE
    the reach of `SegCohGeneric.block_run_g`, whose conclusion is hardcoded to a `CNOT`.
    Mirrors `SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table`, one layer up. -/
theorem qFun_nonconstant_is_not_a_cnot (ct ad p0 p1 : Nat)
    (h01 : p0 ≠ p1) (hca : ct ≠ ad)
    (h0c : p0 ≠ ct) (h0a : p0 ≠ ad) (h1c : p1 ≠ ct) (_h1a : p1 ≠ ad) :
    ∀ tg : Nat, qFun ct ad (flipAt p0) (flipAt p1) ≠ qFun ct ad (flipAt tg) (flipAt tg) := by
  intro tg hEq
  -- `f0`: control SET, address SET  ⟹ the `δ0` branch fires
  set f0 : BasisFn := update (update (fun _ => false) ct true) ad true with hf0def
  have hf0ad : f0 ad = true := update_eq _ _ _
  have hf0ct : f0 ct = true := by
    rw [hf0def, update_neq _ ad ct true hca, update_eq]
  have hf0p0 : f0 p0 = false := by
    rw [hf0def, update_neq _ ad p0 true h0a, update_neq _ ct p0 true h0c]
  have hp0 : p0 = tg := by
    refine flipAt_eq_target p0 tg f0 hf0p0 ?_
    have hx := congrFun hEq f0
    rw [qFun, qFun, hf0ct, hf0ad] at hx
    exact hx
  -- `f1`: control SET, address CLEAR ⟹ the `δ1` branch fires
  set f1 : BasisFn := update (fun _ => false) ct true with hf1def
  have hf1ct : f1 ct = true := update_eq _ _ _
  have hf1ad : f1 ad = false := by rw [hf1def, update_neq _ ct ad true (Ne.symm hca)]
  have hf1p1 : f1 p1 = false := by rw [hf1def, update_neq _ ct p1 true h1c]
  have hp1 : p1 = tg := by
    refine flipAt_eq_target p1 tg f1 hf1p1 ?_
    have hx := congrFun hEq f1
    rw [qFun, qFun, hf1ct, hf1ad] at hx
    exact hx
  exact h01 (hp0.trans hp1.symm)

/-- …and the same control phrased on the DEPTH-1 `wordMap`, i.e. exactly the `δ0`/`δ1` pair that
    `segChan_run_gen` feeds to `block_run_gen` at `d = 1` for the table `T = [T₀, T₁]`. -/
theorem wordMap_nonconstant_level_is_not_a_cnot (ct addrB p0 p1 : Nat)
    (h01 : p1 ≠ p0) (hca : ct ≠ addrB)
    (h0c : p0 ≠ ct) (h0a : p0 ≠ addrB) (h1c : p1 ≠ ct) (h1a : p1 ≠ addrB) :
    ∀ tg : Nat,
      qFun ct addrB (wordMap addrB (word2 p0 p1) 0 (0 + 2 ^ 0))
        (wordMap addrB (word2 p0 p1) 0 0)
      ≠ qFun ct addrB (flipAt tg) (flipAt tg) :=
  qFun_nonconstant_is_not_a_cnot ct addrB p1 p0 h01 hca h1c h1a h0c h0a

/-! ## §6 NOTHING IS TRADED AWAY — BOTH ORIGINAL THEOREMS RE-DERIVED

`SegCohGeneric.vUg dim an ct ad tg` is *definitionally* `vUgen dim an ct ad (CX an tg) (CX an tg)`
and `SegCohGeneric.segChan … tg d ct cb` is `segChanG` at the constant leaf, so the two headline
theorems come back verbatim.  The `example … := rfl` after each is the PIN that the re-derived
statement is character-for-character the original one. -/

theorem vUg_is_vUgen (dim an ct ad tg : Nat) :
    vUg dim an ct ad tg
      = vUgen dim an ct ad (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim))
          (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim)) := rfl

/-- **`SegCohGeneric.block_run_g`, RE-DERIVED FROM `block_run_gen`.** -/
theorem block_run_g_of_gen (dim an ct ad tg r : Nat)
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
  have hL : CtlOp dim an (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim)) (flipAt tg) :=
    CtlOp_CNOT dim an tg han htg h4
  have hbl : Blind (flipAt tg) an := Blind_flipAt tg an h4
  have hfc : Fixes (flipAt tg) ct := (Blind_flipAt tg ct h5).toFixes
  have hfa : Fixes (flipAt tg) ad := (Blind_flipAt tg ad h6).toFixes
  have hfr : Fixes (flipAt tg) r := (Blind_flipAt tg r hrt).toFixes
  exact block_run_gen dim an ct ad r
    (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim))
    (uc_eval (BaseUCom.CNOT an tg : BaseUCom dim))
    (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim)) (flipAt tg) (flipAt tg)
    han hct had hr h1 h2 h3 hra hrc hrd hL hL hbl hbl hfc hfc hfa hfa hfr hfr
    (BasisOp_CNOT dim ct tg ad hct htg h5) v hva hvr

/-- THE PIN: same statement as `SegCohGeneric.block_run_g`, argument for argument. -/
example : @SegCohGeneric.block_run_g = @block_run_g_of_gen := rfl

theorem segChanG_eq_segChan (dim addrB ancB tg : Nat) :
    ∀ (d ct cb wb : Nat),
      segChanG dim addrB ancB (fun c _ => Com.embedU (BaseUCom.CNOT c tg : BaseUCom dim))
          d ct cb wb
        = segChan dim addrB ancB tg d ct cb
  | 0,     _,  _,  _  => rfl
  | d + 1, ct, cb, wb => by
      rw [segChanG_succ, segChan_succ,
        segChanG_eq_segChan dim addrB ancB tg d (ancB + d) cb (wb + 2 ^ d),
        segChanG_eq_segChan dim addrB ancB tg d (ancB + d) (cb + 2 ^ d - 1) wb]

/-- **`SegCohGeneric.segChan_run`, RE-DERIVED FROM `segChan_run_gen`.** -/
theorem segChan_run_of_gen (dim addrB ancB tg : Nat) (d : Nat) :
    ∀ (ct cb : Nat) (v : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      addrB + d ≤ ancB → ancB + d ≤ tg → tg < dim → ancB + d ≤ ct → ct ≠ tg → ct < dim →
      tg < cb → ct < cb → cb + 2 ^ d ≤ dim + 1 →
      (∀ j, j < d → BaseUCom.proj (ancB + j) dim false * v = v) →
      (∀ r ∈ recBand cb d, BaseUCom.proj r dim false * v = v) →
      c_eval (segChan dim addrB ancB tg d ct cb) (v * vᴴ)
        = mix dim (recBand cb d)
            (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ • ((uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)
                * (uc_eval (BaseUCom.CNOT ct tg : BaseUCom dim) * v)ᴴ)) := by
  intro ct cb v hA hB htg hC hcne hct hRt hRc hRd hanc hrec
  have key := segChan_run_gen dim addrB ancB
      (fun c _ => Com.embedU (BaseUCom.CNOT c tg : BaseUCom dim))
      (fun _ => flipAt tg)
      (fun _ c _ => uc_eval (BaseUCom.CNOT c tg : BaseUCom dim))
      (fun w => w ≠ tg)
      (fun _ w hS => Blind_flipAt tg w hS)
      (by intro c wb x; exact cEval_embedU_pureg dim (BaseUCom.CNOT c tg) x)
      (by
        intro w c wb hw hS hc hSc hwc
        exact XCov_CNOT dim w c tg hw hc htg hSc hwc hS)
      d ct cb 0 v
      (by
        intro e c wb _ _ hc hS f
        rw [wordMap_const addrB tg e wb f]
        exact CtlOp_CNOT dim c tg hc htg hS f)
      hA (by omega) hC hct hRc hRd hcne
      (fun j hj => by omega) (fun j hj => by omega)
      (fun r hr => by have := recBand_bounds cb d r hr; omega)
      hanc hrec
  rw [segChanG_eq_segChan dim addrB ancB tg d ct cb 0] at key
  exact key

/-- THE PIN: same statement as `SegCohGeneric.segChan_run`, argument for argument. -/
example : @SegCohGeneric.segChan_run = @segChan_run_of_gen := rfl

/-! ### ⚠ WHAT THE COLLAPSE ACTUALLY NEEDS — the answer to the involutivity question

**NEITHER involutivity of each `Lᵢ` NOR `L0 * L1 = L1 * L0` is required.**  The five-gate
"cancellation" of `SegCohGeneric.vUg` is NOT a cancellation of the two data operators at all; it
is the `an`-bookkeeping `a → a ⊕ ct → a` around them, where `a = ct ∧ ad`.  Because
`a = ct ∧ ad` and `b = a ⊕ ct = ct ∧ ¬ad` are MUTUALLY EXCLUSIVE, at most one of `L0`, `L1` is
ever active on a given basis branch, so they never meet.  What IS needed is exactly:

* `CtlOp dim an Lᵢ δᵢ` — each `Lᵢ` is CONTROLLED on the shared ancilla `an` (this is what makes
  the exclusivity bite, and it is preserved by the recursion: `qFun` is again of that shape);
* `Blind δᵢ an` — the body neither reads nor writes `an` (used in `ctl_step`);
* `Fixes δᵢ w` for `w ∈ {ct, ad, r}` — the body writes only into the position band.

At the constant table `δ0 = δ1 = flipAt tg` and `qFun` degenerates to `CX(ct,tg)`, which is why
`block_run_g` could hardcode a `CNOT`; §5's control shows that at `δ0 ≠ δ1` no `CNOT` works. -/

#print axioms flipAt_eq_target
#print axioms CtlOp_CNOT
#print axioms Blind_flipAt
#print axioms BasisOp_CNOT
#print axioms wordMap_const
#print axioms qFun_nonconstant_is_not_a_cnot
#print axioms wordMap_nonconstant_level_is_not_a_cnot
#print axioms vUg_is_vUgen
#print axioms segChanG_eq_segChan
#print axioms block_run_g_of_gen
#print axioms segChan_run_of_gen

/-! ## §7 ⚠⚠ THE ANTI-VACUITY WITNESS AT A **NON-CONSTANT** TABLE

§6 satisfies the whole bundle at `T ≡ 1`, where `δ0 = δ1`.  That alone would leave open the
possibility that the generalisation is vacuous exactly where it is supposed to bite.  This section
discharges the WHOLE bundle at `T = [1, 2]` — the shipped `d = 1` lookup of `40_Lookup.prog`,
whose real lowering is `LookupD1.lkupC` — where `δ0 = flipAt 3 ≠ flipAt 2 = δ1`. -/

/-- `LookupD1Run.dataF` — the net data map of the REAL `d = 1` lookup at `T = [1,2]` — IS a
    `qFun` at two DIFFERENT bodies.  (`t1` fires on `ad = 1`, `t2` on `ad = 0`.) -/
theorem dataF_is_qFun (ct ad t1 t2 : Nat) (h12 : t1 ≠ t2) (f : BasisFn) :
    LookupD1Run.dataF ct ad t1 t2 f = qFun ct ad (flipAt t1) (flipAt t2) f := by
  have hg : (update f t1 (!f t1)) t2 = f t2 := update_neq f t1 t2 _ (Ne.symm h12)
  unfold LookupD1Run.dataF qFun flipAt
  cases hc : f ct
  · simp
  · cases ha : f ad
    · simp
    · simp only [Bool.and_true, Bool.xor_true, Bool.xor_self, Bool.xor_false, cond_true]
      rw [← hg, update_self]

theorem BasisOp_wD (n ct ad t1 t2 : Nat)
    (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2) :
    BasisOp n (LookupD1Run.wD n ct ad t1 t2) (qFun ct ad (flipAt t1) (flipAt t2)) := by
  intro f
  rw [LookupD1Run.wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f,
    dataF_is_qFun ct ad t1 t2 h12 f]

/-- the `d = 1` lookup's measure-uncompute prefix IS `vUgen` at TWO DIFFERENT sub-operators. -/
theorem vU2_is_vUgen (n an ct ad t1 t2 : Nat) :
    LookupD1Run.vU2 n an ct ad t1 t2
      = vUgen n an ct ad (uc_eval (BaseUCom.CNOT an t1 : BaseUCom n))
          (uc_eval (BaseUCom.CNOT an t2 : BaseUCom n)) := rfl

/-- ★★★★★★★ **`LookupD1Run.block_run` — THE WORKED NON-CONSTANT CASE — RE-DERIVED FROM
    `block_run_gen`.**  This is the witness that `block_run_gen` is not a dressed-up
    `block_run_g`: here `δ0 = flipAt t1` and `δ1 = flipAt t2` are DIFFERENT, and the conclusion is
    `wD`, which §5 proves is not the basis map of any `CNOT`. -/
theorem block_run_D1_of_gen (n an ct ad t1 t2 r : Nat)
    (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n) (hr : r < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hn1 : an ≠ t1) (hn2 : an ≠ t2) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) (hr1 : r ≠ t1) (hr2 : r ≠ t2)
    (v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ)
    (hva : BaseUCom.proj an n false * v = v)
    (hvr : BaseUCom.proj r n false * v = v) :
    c_eval (LookupD1Run.blockCom n an ct ad r)
        ((LookupD1Run.vU2 n an ct ad t1 t2 * v) * (LookupD1Run.vU2 n an ct ad t1 t2 * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((LookupD1Run.wD n ct ad t1 t2 * v) * (LookupD1Run.wD n ct ad t1 t2 * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom n) * (LookupD1Run.wD n ct ad t1 t2 * v))
            * (uc_eval (BaseUCom.X r : BaseUCom n)
                * (LookupD1Run.wD n ct ad t1 t2 * v))ᴴ) := by
  exact block_run_gen n an ct ad r
    (uc_eval (BaseUCom.CNOT an t1 : BaseUCom n))
    (uc_eval (BaseUCom.CNOT an t2 : BaseUCom n))
    (LookupD1Run.wD n ct ad t1 t2) (flipAt t1) (flipAt t2)
    han hct had hr hca hcn hdn hra hrc hrd
    (CtlOp_CNOT n an t1 han hb1 hn1) (CtlOp_CNOT n an t2 han hb2 hn2)
    (Blind_flipAt t1 an hn1) (Blind_flipAt t2 an hn2)
    (Blind_flipAt t1 ct hc1).toFixes (Blind_flipAt t2 ct hc2).toFixes
    (Blind_flipAt t1 ad ha1).toFixes (Blind_flipAt t2 ad ha2).toFixes
    (Blind_flipAt t1 r hr1).toFixes (Blind_flipAt t2 r hr2).toFixes
    (BasisOp_wD n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12) v hva hvr

/-- THE PIN: same statement as `LookupD1Run.block_run`, argument for argument. -/
example : @LookupD1Run.block_run = @block_run_D1_of_gen := rfl

/-! ### the depth induction, instantiated at `T = [1,2]` -/

/-- the leaf of the two-word table: word `0` writes `p0`, later words write `p1`. -/
noncomputable def leafW (dim p0 p1 : Nat) : Nat → Nat → BaseCom dim
  | c, 0     => Com.embedU (BaseUCom.CNOT c p0 : BaseUCom dim)
  | c, _ + 1 => Com.embedU (BaseUCom.CNOT c p1 : BaseUCom dim)

/-- the realising matrices, depth by depth.  At depth `≥ 1` and word base `0` this is
    `LookupD1Run.wD` — the ADDRESS-DEPENDENT write, not a `CNOT`. -/
noncomputable def QopW (dim addrB p0 p1 : Nat) : Nat → Nat → Nat → Square dim
  | 0,     c, 0     => uc_eval (BaseUCom.CNOT c p0 : BaseUCom dim)
  | 0,     c, _ + 1 => uc_eval (BaseUCom.CNOT c p1 : BaseUCom dim)
  | _ + 1, c, 0     => LookupD1Run.wD dim c addrB p1 p0
  | _ + 1, c, _ + 1 => uc_eval (BaseUCom.CNOT c p1 : BaseUCom dim)

/-- past word `0` the two-word table is constant again, so its depth-1 map is a plain flip. -/
theorem wordMap_word2_succ_base (addrB p0 p1 : Nat) (k : Nat) (f : BasisFn) :
    wordMap addrB (word2 p0 p1) 1 (k + 1) f = flipAt p1 f := by
  show cond (f (addrB + 0)) (word2 p0 p1 (k + 1 + 2 ^ 0) f) (word2 p0 p1 (k + 1) f) = flipAt p1 f
  cases f (addrB + 0) <;> rfl

/-- ★★★★★★★ **THE WHOLE BUNDLE OF `segChan_run_gen`, DISCHARGED AT A NON-CONSTANT TABLE.**
    Layout = the shipped `d = 1` lookup: `dim = 6`, address wire `0`, ancilla `1`, positions
    `2, 3`, control `4`, record `5`.  The net operator that comes out is `wD 6 4 0 3 2`. -/
theorem segChanG_run_at_nonconstant_table (v : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ)
    (hv1 : BaseUCom.proj 1 6 false * v = v) (hv5 : BaseUCom.proj 5 6 false * v = v) :
    c_eval (segChanG 6 0 1 (leafW 6 2 3) 1 4 5 0) (v * vᴴ)
      = mix 6 [5] ((2 : ℂ)⁻¹
          • ((LookupD1Run.wD 6 4 0 3 2 * v) * (LookupD1Run.wD 6 4 0 3 2 * v)ᴴ)) := by
  have key := segChan_run_gen 6 0 1 (leafW 6 2 3) (word2 2 3) (QopW 6 0 2 3)
      (fun w => w ≠ 2 ∧ w ≠ 3)
      (by
        intro wb w hS
        cases wb
        · exact Blind_flipAt 2 w hS.1
        · exact Blind_flipAt 3 w hS.2)
      (by intro c wb x; cases wb <;> exact cEval_embedU_pureg 6 _ x)
      (by
        intro w c wb hw hS hc hSc hwc
        cases wb
        · exact XCov_CNOT 6 w c 2 hw hc (by norm_num) hSc.1 hwc hS.1
        · exact XCov_CNOT 6 w c 3 hw hc (by norm_num) hSc.2 hwc hS.2)
      1 4 5 0 v
      (by
        intro e c wb he hle hc hS
        interval_cases e
        · cases wb
          · exact CtlOp_CNOT 6 c 2 hc (by norm_num) hS.1
          · exact CtlOp_CNOT 6 c 3 hc (by norm_num) hS.2
        · cases wb
          · exact BasisOp_wD 6 c 0 3 2 hc (by norm_num) (by norm_num) (by norm_num)
              (by omega) hS.2 hS.1 (by norm_num) (by norm_num) (by norm_num)
          · intro f
            show uc_eval (BaseUCom.CNOT c 3 : BaseUCom 6) * f_to_vec 6 f = _
            rw [CtlOp_CNOT 6 c 3 hc (by norm_num) hS.2 f,
              wordMap_word2_succ_base 0 2 3 _ f])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by intro j hj; interval_cases j; norm_num)
      (by intro j hj; interval_cases j; norm_num)
      (by intro r hr; rw [show recBand 5 1 = [5] from rfl] at hr; simp at hr; omega)
      (by intro j hj; interval_cases j; exact hv1)
      (by intro r hr; rw [show recBand 5 1 = [5] from rfl] at hr
          have : r = 5 := by simpa using hr
          subst this; exact hv5)
  rw [show recBand 5 1 = [5] from rfl,
    show ((2 : ℂ) ^ (2 ^ 1 - 1))⁻¹ = (2 : ℂ)⁻¹ from by norm_num] at key
  exact key

/-- ★ …and the bundle is satisfied by a NON-ZERO state, so the conclusion is not about the zero
    channel. -/
theorem segChanG_nonconstant_witness_is_nonzero :
    ∃ v : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ,
      BaseUCom.proj 1 6 false * v = v ∧ BaseUCom.proj 5 6 false * v = v ∧ v * vᴴ ≠ 0 := by
  refine ⟨f_to_vec 6 (fun _ => false), ?_, ?_, ListDriver.pure_ne_zero 6 (fun _ => false)⟩
  · rw [proj_false_on_f_to_vec 6 1 (by norm_num)]; simp
  · rw [proj_false_on_f_to_vec 6 5 (by norm_num)]; simp

/-- ★★★★★★ **AND THE DATA MAP IT RUNS ON IS NOT ANY CONSTANT TABLE'S.**  The depth-1 `wordMap` at
    `T = [T₀, T₁]` differs from `wordMap` at EVERY constant table — the direct analogue of
    `SegCohGeneric.lkSeg_leaves_differ_at_a_nonconstant_table`, one layer up (there: the leaf
    CIRCUITS differ; here: the depth-1 net DATA MAP differs, which is what `block_run_gen`
    consumes). -/
theorem wordMap_word2_ne_wordMap_const (addrB p0 p1 : Nat)
    (h01 : p0 ≠ p1) (_ha0 : addrB ≠ p0) (ha1 : addrB ≠ p1) :
    ∀ tg : Nat,
      wordMap addrB (word2 p0 p1) 1 0 ≠ wordMap addrB (fun _ => flipAt tg) 1 0 := by
  intro tg hEq
  have hEq' : ∀ f : BasisFn, cond (f addrB) (flipAt p1 f) (flipAt p0 f) = flipAt tg f := by
    intro f
    rw [show cond (f addrB) (flipAt p1 f) (flipAt p0 f) = wordMap addrB (word2 p0 p1) 1 0 f
        from rfl, hEq, wordMap_const addrB tg 1 0 f]
  have hp0 : p0 = tg := by
    refine flipAt_eq_target p0 tg (fun _ => false) rfl ?_
    have hx := hEq' (fun _ => false)
    simpa using hx
  have hp1 : p1 = tg := by
    refine flipAt_eq_target p1 tg (update (fun _ => false) addrB true)
      (update_neq _ addrB p1 true (Ne.symm ha1)) ?_
    have hx := hEq' (update (fun _ => false) addrB true)
    rw [update_eq] at hx
    exact hx
  exact h01 (hp0.trans hp1.symm)

/-- ★★★★★★★ **AND IT IS NOT A LOOKALIKE: THE REAL `d = 1` LOOKUP LOWERING *IS* `X 4` FOLLOWED BY
    THE GENERIC CHANNEL AT `T = [1,2]`.**  `LookupD1.lkupC` is the `Option.get` of the actual
    `elabAt … |>.toBaseCom` (see `LookupD1Run.lkupCom_pin`); `segChanG` differs from it only by the
    leading `X(ctlW)` and the `Com.cskip`s the `for`-loop leaves where `T`'s bit is `0`.
    This is the `segChan_is_the_lowering` analogue for the NON-CONSTANT table. -/
theorem lkupC_is_X_then_segChanG (ρ : DensityMat 6) :
    c_eval LookupD1.lkupC ρ
      = c_eval (Com.useq (Com.embedU (BaseUCom.X 4 : BaseUCom 6))
          (segChanG 6 0 1 (leafW 6 2 3) 1 4 5 0)) ρ := by
  rw [LookupD1Run.lkupCom_pin]
  simp only [LookupD1Run.lkupCom, segChanG_succ, segChanG_zero, leafW,
    LookupD1Run.blockCom, LookupD1Run.bodyCom, blockComg, bodyComg,
    FormalRV.Framework.BaseCom.c_eval_useq, FormalRV.Framework.BaseCom.c_eval_skip]
  -- the ONLY residual difference is `Gate.toUCom 6 (Gate.CCX a b c)` vs `BaseUCom.CCX a b c`
  rfl

/-! ### ⚠ THE ONE RESIDUAL, AS A SELF-CONTAINED `def` -/

/-- ⚠ **THE ONLY DEMAND `segChan_run_gen` MAKES THAT THIS FILE DOES NOT CONSTRUCT.**  For each
    depth `e ≤ d` it needs a MATRIX whose basis action is the depth-`e` address-selected write.
    Such a matrix exists mathematically whenever each `word wb` is a permutation of basis
    assignments (a QROM write is: it is an XOR), but this file builds no GENERIC basis-permutation
    matrix constructor — the family is supplied by the caller.  Both witnesses below discharge it:
    `_const` at EVERY depth, `_word2` at the non-constant table up to depth 1.  Closing the
    residual = building `Qop` once and for all from `word`. -/
def RealiserFamily (dim addrB ancB d : Nat) (word : Nat → BasisFn → BasisFn)
    (S : Nat → Prop) : Prop :=
  ∃ Qop : Nat → Nat → Nat → Square dim,
    ∀ e ct' wb', e ≤ d → ancB ≤ ct' → ct' < dim → S ct' →
      CtlOp dim ct' (Qop e ct' wb') (wordMap addrB word e wb')

theorem RealiserFamily_const (dim addrB ancB d tg : Nat) (htg : tg < dim) :
    RealiserFamily dim addrB ancB d (fun _ => flipAt tg) (fun w => w ≠ tg) :=
  ⟨fun _ c _ => uc_eval (BaseUCom.CNOT c tg : BaseUCom dim), by
    intro e c wb _ _ hc hS f
    rw [wordMap_const addrB tg e wb f]
    exact CtlOp_CNOT dim c tg hc htg hS f⟩

theorem RealiserFamily_word2 :
    RealiserFamily 6 0 1 1 (word2 2 3) (fun w => w ≠ 2 ∧ w ≠ 3) :=
  ⟨QopW 6 0 2 3, by
    intro e c wb he hle hc hS
    interval_cases e
    · cases wb
      · exact CtlOp_CNOT 6 c 2 hc (by norm_num) hS.1
      · exact CtlOp_CNOT 6 c 3 hc (by norm_num) hS.2
    · cases wb
      · exact BasisOp_wD 6 c 0 3 2 hc (by norm_num) (by norm_num) (by norm_num)
          (by omega) hS.2 hS.1 (by norm_num) (by norm_num) (by norm_num)
      · intro f
        show uc_eval (BaseUCom.CNOT c 3 : BaseUCom 6) * f_to_vec 6 f = _
        rw [CtlOp_CNOT 6 c 3 hc (by norm_num) hS.2 f, wordMap_word2_succ_base 0 2 3 _ f]⟩

#print axioms RealiserFamily_const
#print axioms RealiserFamily_word2
#print axioms lkupC_is_X_then_segChanG
#print axioms dataF_is_qFun
#print axioms BasisOp_wD
#print axioms vU2_is_vUgen
#print axioms block_run_D1_of_gen
#print axioms segChanG_run_at_nonconstant_table
#print axioms segChanG_nonconstant_witness_is_nonzero
#print axioms wordMap_word2_ne_wordMap_const

end FormalRV.QParamSpec.CorpusLookup.SegCohNonConst
