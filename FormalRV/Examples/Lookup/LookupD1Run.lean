/-
  **`lookupResidual` IS DISCHARGED — the `lookup` PROGRAM ROW OF `40_Lookup.prog` HOLDS AT `d = 1`,
  on the REAL lowering `lkupC`, with NO hypotheses.**

  Structure copied from `Corpus/Lookup/SegCohD2Run.lean` (the worked example at THREE
  measurements); this is the ONE-measurement case, so `allMasks [5]` is a two-branch split.

  ⚠ THE ONE STRUCTURAL DIFFERENCE FROM THE SIBLING: the two `CX(anc, pos)` writes of a `d = 1`
  lookup go to **DIFFERENT** target wires (`T[1] = 2` sets wire 3, `T[0] = 1` sets wire 2), so the
  net data unitary is NOT a `CNOT`: it is `t1 ^= ct∧ad , t2 ^= ct∧¬ad` (`wD`).  That is the whole
  content of a lookup — an address-DEPENDENT write — and it is why `SegCohD2Run.vU_basis` cannot be
  reused verbatim.  (`SegCohD2Run` runs at the CONSTANT table `T ≡ 1`, where both leaves are the
  same circuit; `lkup_write_is_address_dependent` in §L is the control that this file is not that.)

  ## WHAT IS PROVED (all `#print axioms`-clean; no `sorry`, no `axiom`, no `native_decide`)
  * §A–§H  the block machinery, GENERIC in the width `n` and in the six wire indices
           `an, ct, ad, t1, t2, r` — `block_run_at_another_layout` fires it at `dim = 12`.
  * §I     `lkupCom_pin : lkupC = lkupCom` by `rfl` — the REAL lowering, not a lookalike — and
           `lkup_run`, the whole program's channel as a two-branch `branchSum` over wire `5`.
  * §J     the spec half off the parse (`preKetL_pin`/`postKetL_pin` are `rfl`), `xorValL`
           (`xorLow(2, y, T[k]) = y ^^^ T[k]`), and `outVecL_is_wD`.
  * §K     `lookupResidual_holds` and `lookup_row_at_d1 : specTriple lkLookupReq lkDefs 64 ctxL 6
           lkupC` — a CLOSED `Prop`, no arguments, no side conditions.
  * §L     two controls: the write is address-dependent, and the channel is not the identity.
  * §M     what generalising costs, with the fuel and record band MEASURED at `d = 1,2,3`.

  ⚠⚠ **DELIBERATELY NOT `lookup_correct`** — see the docstring on `lookup_row_at_d1`.
-/
import FormalRV.Examples.Lookup.LookupD1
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

namespace FormalRV.Examples.Lookup.LookupD1Run

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.LookupD1
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Shor.MeasuredANDUncompute (f_to_vec_CZ)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §0 THE FOUR HELPERS SHARED WITH `SegCohD2Run` — inlined so this file's import closure is
just `LookupD1` plus `Core`, and does NOT drag in the `d = 2` lane. -/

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

theorem flatMap_singleton {α β : Type} (f : α → β) :
    ∀ (l : List α), l.flatMap (fun a => [f a]) = l.map f
  | []     => rfl
  | a :: t => by rw [List.flatMap_cons, flatMap_singleton f t]; rfl

theorem bindPure {α β : Type} (f : α → β) (l : List α) :
    (l >>= fun a => pure (f a)) = l.map f := flatMap_singleton f l

/-- ★★★★★ **THE `toVec` NORMAL FORM OF A `Σ k . α(k) · basisWriter`.** -/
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

/-! ## §A THE NET DATA UNITARY — `t1 ^= ct∧ad`, `t2 ^= ct∧¬ad`

⚠ This is where `lookup` differs from `unaryQROMSegCoh` at a CONSTANT table: the two branches of
the unary recursion write to two DIFFERENT position wires, so what survives the measure-uncompute
is a pair of Toffolis, not a `CNOT`. -/

/-- the assignment the data half of one `d = 1` lookup block performs. -/
def dataF (ct ad t1 t2 : Nat) (f : Nat → Bool) : Nat → Bool :=
  update (update f t1 (xor (f t1) (f ct && f ad))) t2 (xor (f t2) (xor (f ct && f ad) (f ct)))

theorem dataF_neq (ct ad t1 t2 w : Nat) (f : Nat → Bool) (h1 : w ≠ t1) (h2 : w ≠ t2) :
    dataF ct ad t1 t2 f w = f w := by
  simp [dataF, update, h1, h2]

/-- `t1 ^= ct∧ad ; t2 ^= ct∧ad ; t2 ^= ct` — three gates, and the last two compose to `ct∧¬ad`. -/
noncomputable def wD (n ct ad t1 t2 : Nat) : Square n :=
  uc_eval (BaseUCom.CNOT ct t2 : BaseUCom n) *
    (uc_eval (BaseUCom.CCX ct ad t2 : BaseUCom n) *
      uc_eval (BaseUCom.CCX ct ad t1 : BaseUCom n))

theorem wD_basis (n ct ad t1 t2 : Nat)
    (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2)
    (f : Nat → Bool) :
    wD n ct ad t1 t2 * f_to_vec n f = f_to_vec n (dataF ct ad t1 t2 f) := by
  simp only [wD, Matrix.mul_assoc]
  rw [f_to_vec_CCX n ct ad t1 f hct had hb1 hca hc1 ha1,
    f_to_vec_CCX n ct ad t2 _ hct had hb2 hca hc2 ha2,
    f_to_vec_CNOT_proved n ct t2 _ hct hb2 hc2]
  refine f_to_vec_congr n _ _ (fun i _ => ?_)
  by_cases hi1 : i = t1
  · subst hi1
    simp [dataF, update, h12, Ne.symm h12, hc1, ha1, Ne.symm hc1, Ne.symm ha1]
  · by_cases hi2 : i = t2
    · subst hi2
      simp [dataF, update, h12, Ne.symm h12, hc1, hc2, ha1, ha2,
        Ne.symm hc1, Ne.symm hc2, Ne.symm ha1, Ne.symm ha2, Bool.xor_assoc]
    · simp [dataF, update, hi1, hi2]

/-! ## §B THE UNITARY PREFIX OF THE BLOCK -/

/-- `CCX ct ad an ; CX an t1 ; CX ct an ; CX an t2 ; CX ct an` — measure-uncompute prefix. -/
noncomputable def vU2 (n an ct ad t1 t2 : Nat) : Square n :=
  uc_eval (BaseUCom.CNOT ct an : BaseUCom n) *
    (uc_eval (BaseUCom.CNOT an t2 : BaseUCom n) *
      (uc_eval (BaseUCom.CNOT ct an : BaseUCom n) *
        (uc_eval (BaseUCom.CNOT an t1 : BaseUCom n) *
          uc_eval (BaseUCom.CCX ct ad an : BaseUCom n))))

theorem vU2_basis (n an ct ad t1 t2 : Nat)
    (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hn1 : an ≠ t1) (hn2 : an ≠ t2) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2)
    (f : Nat → Bool) (hf : f an = false) :
    vU2 n an ct ad t1 t2 * f_to_vec n f
      = f_to_vec n (update (dataF ct ad t1 t2 f) an (f ct && f ad)) := by
  simp only [vU2, Matrix.mul_assoc]
  rw [f_to_vec_CCX n ct ad an f hct had han hca hcn hdn,
    f_to_vec_CNOT_proved n an t1 _ han hb1 hn1,
    f_to_vec_CNOT_proved n ct an _ hct han hcn,
    f_to_vec_CNOT_proved n an t2 _ han hb2 hn2,
    f_to_vec_CNOT_proved n ct an _ hct han hcn]
  have s1 := Ne.symm hca; have s2 := Ne.symm hcn; have s3 := Ne.symm hdn
  have s4 := Ne.symm hn1; have s5 := Ne.symm hn2; have s6 := Ne.symm hc1
  have s7 := Ne.symm hc2; have s8 := Ne.symm ha1; have s9 := Ne.symm ha2
  have s10 := Ne.symm h12
  refine f_to_vec_congr n _ _ (fun i _ => ?_)
  by_cases hin : i = an
  · subst hin
    simp [dataF, update, hf, hca, hcn, hdn, hn1, hn2, hc1, hc2, ha1, ha2, h12,
      s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
  · by_cases hi1 : i = t1
    · subst hi1
      simp [dataF, update, hf, hca, hcn, hdn, hn1, hn2, hc1, hc2, ha1, ha2, h12,
        s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]
    · by_cases hi2 : i = t2
      · subst hi2
        simp [dataF, update, hf, hca, hcn, hdn, hn1, hn2, hc1, hc2, ha1, ha2, h12,
          s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, Bool.xor_assoc]
      · simp [dataF, update, hin, hi1, hi2]

/-! ## §C THE `when` BODY — `H ad ; CX ct ad ; H ad ; X an` = `X an ∘ CZ ct ad`

⚠ its `CZ` is a RELATIVE phase (it depends on the ADDRESS), not a global one; `recC5` is what
cancels it.  Reading `H;CX;H` as invisible breaks the DATA marginal, not merely a phase. -/

noncomputable def bodyM (n an ct ad : Nat) : Square n :=
  uc_eval (BaseUCom.X an : BaseUCom n) * uc_eval (BaseUCom.CZ ct ad : BaseUCom n)

theorem bodyM_basis (n an ct ad : Nat) (han : an < n) (hct : ct < n) (had : ad < n)
    (h1 : ct ≠ ad) (f : Nat → Bool) :
    bodyM n an ct ad * f_to_vec n f
      = (if f ct && f ad then (-1 : ℂ) else 1) • f_to_vec n (update f an (!f an)) := by
  simp only [bodyM, Matrix.mul_assoc]
  rw [f_to_vec_CZ n ct ad hct had h1 f, Matrix.mul_smul, f_to_vec_X_uc_eval n an han f]

/-! ## §D THE TWO BRANCH IDENTITIES -/

theorem branch0 (n an ct ad t1 t2 : Nat)
    (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hn1 : an ≠ t1) (hn2 : an ≠ t2) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2) :
    BaseUCom.proj an n false
        * (uc_eval (BaseUCom.H an : BaseUCom n)
            * (vU2 n an ct ad t1 t2 * BaseUCom.proj an n false))
      = hh • (wD n ct ad t1 t2 * BaseUCom.proj an n false) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec n an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vU2_basis n an ct ad t1 t2 han hct had hb1 hb2 hca hcn hdn hn1 hn2 hc1 hc2 ha1 ha2 h12
            f hfa,
        f_to_vec_H_uc_eval n an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f]
      rw [update_eq, update_idem, update_idem]
      rw [proj_false_on_f_to_vec n an han (update (dataF ct ad t1 t2 f) an false),
        proj_false_on_f_to_vec n an han (update (dataF ct ad t1 t2 f) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, add_zero]
      rw [show update (dataF ct ad t1 t2 f) an false = dataF ct ad t1 t2 f from by
          rw [show (false : Bool) = dataF ct ad t1 t2 f an from by
            rw [dataF_neq ct ad t1 t2 an f hn1 hn2, hfa], update_self]]
      rfl

theorem branch1 (n an ct ad t1 t2 : Nat)
    (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hn1 : an ≠ t1) (hn2 : an ≠ t2) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2) :
    BaseUCom.proj an n true
        * (uc_eval (BaseUCom.H an : BaseUCom n)
            * (vU2 n an ct ad t1 t2 * BaseUCom.proj an n false))
      = hh • (bodyM n an ct ad * (wD n ct ad t1 t2 * BaseUCom.proj an n false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec n an han f]
  cases hfa : f an with
  | true => simp only [if_pos, Matrix.mul_zero, smul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [vU2_basis n an ct ad t1 t2 han hct had hb1 hb2 hca hcn hdn hn1 hn2 hc1 hc2 ha1 ha2 h12
            f hfa,
        f_to_vec_H_uc_eval n an han, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f]
      rw [update_eq, update_idem, update_idem]
      rw [proj_true_on_f_to_vec n an han (update (dataF ct ad t1 t2 f) an false),
        proj_true_on_f_to_vec n an han (update (dataF ct ad t1 t2 f) an true),
        update_eq, update_eq]
      simp only [if_pos, if_neg (by simp : ¬((false : Bool) = true)), smul_zero, zero_add]
      rw [bodyM_basis n an ct ad han hct had hca (dataF ct ad t1 t2 f)]
      rw [dataF_neq ct ad t1 t2 ct f hc1 hc2, dataF_neq ct ad t1 t2 ad f ha1 ha2,
        dataF_neq ct ad t1 t2 an f hn1 hn2, hfa]
      simp only [Bool.not_false]
      rw [smul_smul]
      congr 1
      show _ = ((Real.sqrt 2 : ℂ) / 2) * _
      ring

/-! ## §E THE RECORD-WIRE IDENTITIES -/

section Rec
variable (n an ct ad t1 t2 r : Nat)

theorem recC3 (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n) (hr : r < n)
    (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2) (ha1 : ad ≠ t1) (ha2 : ad ≠ t2)
    (h12 : t1 ≠ t2) (hr1 : r ≠ t1) (hr2 : r ≠ t2) :
    BaseUCom.proj r n false * (wD n ct ad t1 t2 * BaseUCom.proj r n false)
      = wD n ct ad t1 t2 * BaseUCom.proj r n false := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec n r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f,
        proj_false_on_f_to_vec n r hr, dataF_neq ct ad t1 t2 r f hr1 hr2, hfr]
      simp

theorem recC4 (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n) (hr : r < n)
    (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2) (ha1 : ad ≠ t1) (ha2 : ad ≠ t2)
    (h12 : t1 ≠ t2) (hr1 : r ≠ t1) (hr2 : r ≠ t2) :
    BaseUCom.proj r n true * (wD n ct ad t1 t2 * BaseUCom.proj r n false) = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec n r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      rw [wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f,
        proj_true_on_f_to_vec n r hr, dataF_neq ct ad t1 t2 r f hr1 hr2, hfr]
      simp

theorem recC1 (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hr : r < n) (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2) (ha1 : ad ≠ t1) (ha2 : ad ≠ t2)
    (h12 : t1 ≠ t2) (hr1 : r ≠ t1) (hr2 : r ≠ t2) (hra : r ≠ an) :
    BaseUCom.proj r n true
        * (uc_eval (BaseUCom.X r : BaseUCom n)
            * (bodyM n an ct ad * (wD n ct ad t1 t2 * BaseUCom.proj r n false)))
      = uc_eval (BaseUCom.X r : BaseUCom n)
          * (bodyM n an ct ad * (wD n ct ad t1 t2 * BaseUCom.proj r n false)) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [proj_false_on_f_to_vec n r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (dataF ct ad t1 t2 f) an (!(dataF ct ad t1 t2 f) an)) r = false := by
        rw [update_neq _ _ _ _ hra, dataF_neq ct ad t1 t2 r f hr1 hr2, hfr]
      rw [wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f,
        bodyM_basis n an ct ad han hct had hca, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval n r hr, proj_true_on_f_to_vec n r hr, update_eq, hg]
      simp

theorem recC2 (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n)
    (hr : r < n) (hca : ct ≠ ad) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2) (ha1 : ad ≠ t1) (ha2 : ad ≠ t2)
    (h12 : t1 ≠ t2) (hr1 : r ≠ t1) (hr2 : r ≠ t2) (hra : r ≠ an) :
    BaseUCom.proj r n false
        * (uc_eval (BaseUCom.X r : BaseUCom n)
            * (bodyM n an ct ad * (wD n ct ad t1 t2 * BaseUCom.proj r n false))) = 0 := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc, Matrix.zero_mul]
  rw [proj_false_on_f_to_vec n r hr f]
  cases hfr : f r with
  | true => simp only [if_pos, Matrix.mul_zero]
  | false =>
      simp only [if_neg (by simp : ¬((false : Bool) = true))]
      have hg : (update (dataF ct ad t1 t2 f) an (!(dataF ct ad t1 t2 f) an)) r = false := by
        rw [update_neq _ _ _ _ hra, dataF_neq ct ad t1 t2 r f hr1 hr2, hfr]
      rw [wD_basis n ct ad t1 t2 hct had hb1 hb2 hca hc1 hc2 ha1 ha2 h12 f,
        bodyM_basis n an ct ad han hct had hca, Matrix.mul_smul, Matrix.mul_smul,
        f_to_vec_X_uc_eval n r hr, proj_false_on_f_to_vec n r hr, update_eq, hg]
      simp

/-- ★★★★★ **THE `when` BODY'S RELATIVE PHASE CANCELS.**  `Bd · X_r · Bd = X_r`. -/
theorem recC5 (han : an < n) (hct : ct < n) (had : ad < n) (hr : r < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) :
    bodyM n an ct ad * (uc_eval (BaseUCom.X r : BaseUCom n) * bodyM n an ct ad)
      = uc_eval (BaseUCom.X r : BaseUCom n) := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  simp only [Matrix.mul_assoc]
  rw [bodyM_basis n an ct ad han hct had hca f, Matrix.mul_smul,
    f_to_vec_X_uc_eval n r hr, Matrix.mul_smul]
  rw [show update (update f an (!f an)) r (!(update f an (!f an)) r)
        = update (update f r (!f r)) an (!f an) from by
      rw [update_neq f an r (!f an) hra]
      exact update_comm f an r (!f an) (!f r) (Ne.symm hra)]
  rw [bodyM_basis n an ct ad han hct had hca, smul_smul]
  rw [update_neq _ _ _ _ hcn, update_neq _ _ _ _ (Ne.symm hrc),
    update_neq _ _ _ _ hdn, update_neq _ _ _ _ (Ne.symm hrd),
    update_eq, Bool.not_not]
  have hfin : update (update (update f r (!f r)) an (!f an)) an (f an) = update f r (!f r) := by
    rw [update_idem]
    have hx : (update f r (!f r)) an = f an := update_neq f r an (!f r) (Ne.symm hra)
    rw [← hx, update_self]
  rw [hfin, f_to_vec_X_uc_eval n r hr f]
  cases hb : (f ct && f ad) <;> simp

end Rec

/-! ## §F DENSITY BOOKKEEPING -/

theorem cEval_embedU_pure (n : Nat) (U : BaseUCom n) (v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (Com.embedU U) (v * vᴴ) = (uc_eval U * v) * (uc_eval U * v)ᴴ := by
  show uc_eval U * (v * vᴴ) * (uc_eval U)ᴴ = _
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem outerSmul (n : Nat) (c : ℂ) (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    (c • x) * (c • x)ᴴ = (c * (starRingEnd ℂ) c) • (x * xᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

theorem outerOfMul (n : Nat) (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hP : Pᴴ = P)
    (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    (P * x) * (P * x)ᴴ = P * (x * xᴴ) * P := by
  rw [Matrix.conjTranspose_mul, hP]
  simp only [Matrix.mul_assoc]

theorem cEvalMeasPure1 (n m : Nat) (T E : BaseCom n) (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ)
      = c_eval T ((BaseUCom.proj m n true * x) * (BaseUCom.proj m n true * x)ᴴ)
        + c_eval E ((BaseUCom.proj m n false * x) * (BaseUCom.proj m n false * x)ᴴ) := by
  -- ⚠ `proj_conjTranspose` MOVED to `Core/UComUnitary.lean` and takes `(q dim b)` — the OPPOSITE
  --   order to the `(n m)` this file passes.  Qualified and re-ordered, not re-proved.
  rw [FormalRV.Framework.BaseCom.c_eval_meas,
    BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose,
    ← outerOfMul n _ (BaseUCom.proj_conjTranspose m n true) x,
    ← outerOfMul n _ (BaseUCom.proj_conjTranspose m n false) x]

theorem cEvalMeasPure2 (n m : Nat) (T E : BaseCom n) (x y : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (Com.meas m T E) (x * xᴴ + y * yᴴ)
      = c_eval T ((BaseUCom.proj m n true * x) * (BaseUCom.proj m n true * x)ᴴ
                  + (BaseUCom.proj m n true * y) * (BaseUCom.proj m n true * y)ᴴ)
        + c_eval E ((BaseUCom.proj m n false * x) * (BaseUCom.proj m n false * x)ᴴ
                  + (BaseUCom.proj m n false * y) * (BaseUCom.proj m n false * y)ᴴ) := by
  rw [FormalRV.Framework.BaseCom.c_eval_meas,
    BaseUCom.proj_conjTranspose, BaseUCom.proj_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul,
    ← outerOfMul n _ (BaseUCom.proj_conjTranspose m n true),
    ← outerOfMul n _ (BaseUCom.proj_conjTranspose m n false)]

theorem pushComm (n : Nat) {A M : Square n} {v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ}
    (h : A * M = M * A) : A * (M * v) = M * (A * v) := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem suppPush (n w : Nat) (M : Square n) (v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ)
    (hc : BaseUCom.proj w n false * M = M * BaseUCom.proj w n false)
    (hv : BaseUCom.proj w n false * v = v) :
    BaseUCom.proj w n false * (M * v) = M * v := by
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hv]

theorem PR_X (n w w' : Nat) (h : w ≠ w') :
    BaseUCom.proj w n false * uc_eval (BaseUCom.X w' : BaseUCom n)
      = uc_eval (BaseUCom.X w' : BaseUCom n) * BaseUCom.proj w n false := by
  rw [uc_eval_X_eq, proj_eq_pad]
  exact pad_u_disjoint_comm' n w w' _ σx h

theorem xConj_pureV (n w : Nat) (y : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    xConj n w (y * yᴴ)
      = (uc_eval (BaseUCom.X w : BaseUCom n) * y)
        * (uc_eval (BaseUCom.X w : BaseUCom n) * y)ᴴ := by
  rw [uc_eval_X_eq,
    outerOfMul n _ (by rw [pad_u_conjTranspose, σx_conjTranspose]) y]
  rfl

/-! ## §G THE BLOCK, AS A `BaseCom` -/

noncomputable def bodyCom (n an ct ad : Nat) : BaseCom n :=
  Com.useq (Com.embedU (BaseUCom.H ad))
    (Com.useq (Com.embedU (BaseUCom.CNOT ct ad))
      (Com.useq (Com.embedU (BaseUCom.H ad)) (Com.embedU (BaseUCom.X an))))

noncomputable def blockCom (n an ct ad r : Nat) : BaseCom n :=
  Com.useq (Com.embedU (BaseUCom.H an))
    (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
      (Com.meas r (bodyCom n an ct ad) Com.cskip))

theorem bodyCom_pure (n an ct ad : Nat) (x : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    c_eval (bodyCom n an ct ad) (x * xᴴ)
      = (bodyM n an ct ad * x) * (bodyM n an ct ad * x)ᴴ := by
  have hcz : uc_eval (BaseUCom.CZ ct ad : BaseUCom n)
      = uc_eval (BaseUCom.H ad : BaseUCom n) * uc_eval (BaseUCom.CNOT ct ad : BaseUCom n)
        * uc_eval (BaseUCom.H ad : BaseUCom n) := rfl
  have hb : bodyM n an ct ad * x
      = uc_eval (BaseUCom.X an : BaseUCom n) * (uc_eval (BaseUCom.H ad : BaseUCom n)
          * (uc_eval (BaseUCom.CNOT ct ad : BaseUCom n)
              * (uc_eval (BaseUCom.H ad : BaseUCom n) * x))) := by
    simp only [bodyM, hcz, Matrix.mul_assoc]
  show c_eval (Com.embedU (BaseUCom.X an)) (c_eval (Com.embedU (BaseUCom.H ad))
        (c_eval (Com.embedU (BaseUCom.CNOT ct ad))
          (c_eval (Com.embedU (BaseUCom.H ad)) (x * xᴴ)))) = _
  rw [cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, hb]

/-! ## §H ★★★★★★ THE BLOCK RUN — two equal-weight branches differing by an `X` on the record -/

theorem block_run (n an ct ad t1 t2 r : Nat)
    (han : an < n) (hct : ct < n) (had : ad < n) (hb1 : t1 < n) (hb2 : t2 < n) (hr : r < n)
    (hca : ct ≠ ad) (hcn : ct ≠ an) (hdn : ad ≠ an)
    (hn1 : an ≠ t1) (hn2 : an ≠ t2) (hc1 : ct ≠ t1) (hc2 : ct ≠ t2)
    (ha1 : ad ≠ t1) (ha2 : ad ≠ t2) (h12 : t1 ≠ t2)
    (hra : r ≠ an) (hrc : r ≠ ct) (hrd : r ≠ ad) (hr1 : r ≠ t1) (hr2 : r ≠ t2)
    (v : Matrix (Fin (2 ^ n)) (Fin 1) ℂ)
    (hva : BaseUCom.proj an n false * v = v)
    (hvr : BaseUCom.proj r n false * v = v) :
    c_eval (blockCom n an ct ad r)
        ((vU2 n an ct ad t1 t2 * v) * (vU2 n an ct ad t1 t2 * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((wD n ct ad t1 t2 * v) * (wD n ct ad t1 t2 * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X r : BaseUCom n) * (wD n ct ad t1 t2 * v))
            * (uc_eval (BaseUCom.X r : BaseUCom n) * (wD n ct ad t1 t2 * v))ᴴ) := by
  have hP0 : BaseUCom.proj an n false
      * (uc_eval (BaseUCom.H an : BaseUCom n) * (vU2 n an ct ad t1 t2 * v))
        = hh • (wD n ct ad t1 t2 * v) := by
    have h := congrArg (fun M : Square n => M * v)
      (branch0 n an ct ad t1 t2 han hct had hb1 hb2 hca hcn hdn hn1 hn2 hc1 hc2 ha1 ha2 h12)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hP1 : BaseUCom.proj an n true
      * (uc_eval (BaseUCom.H an : BaseUCom n) * (vU2 n an ct ad t1 t2 * v))
        = hh • (bodyM n an ct ad * (wD n ct ad t1 t2 * v)) := by
    have h := congrArg (fun M : Square n => M * v)
      (branch1 n an ct ad t1 t2 han hct had hb1 hb2 hca hcn hdn hn1 hn2 hc1 hc2 ha1 ha2 h12)
    simp only [Matrix.mul_assoc, Matrix.smul_mul] at h
    rwa [hva] at h
  have hQ0 : BaseUCom.proj r n false * (wD n ct ad t1 t2 * v) = wD n ct ad t1 t2 * v := by
    have h := congrArg (fun M : Square n => M * v)
      (recC3 n ct ad t1 t2 r hct had hb1 hb2 hr hca hc1 hc2 ha1 ha2 h12 hr1 hr2)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hQ1 : BaseUCom.proj r n true * (wD n ct ad t1 t2 * v) = 0 := by
    have h := congrArg (fun M : Square n => M * v)
      (recC4 n ct ad t1 t2 r hct had hb1 hb2 hr hca hc1 hc2 ha1 ha2 h12 hr1 hr2)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hR1 : BaseUCom.proj r n true
      * (uc_eval (BaseUCom.X r : BaseUCom n)
          * (bodyM n an ct ad * (wD n ct ad t1 t2 * v)))
        = uc_eval (BaseUCom.X r : BaseUCom n)
            * (bodyM n an ct ad * (wD n ct ad t1 t2 * v)) := by
    have h := congrArg (fun M : Square n => M * v)
      (recC1 n an ct ad t1 t2 r han hct had hb1 hb2 hr hca hc1 hc2 ha1 ha2 h12 hr1 hr2 hra)
    simp only [Matrix.mul_assoc] at h
    rwa [hvr] at h
  have hR0 : BaseUCom.proj r n false
      * (uc_eval (BaseUCom.X r : BaseUCom n)
          * (bodyM n an ct ad * (wD n ct ad t1 t2 * v))) = 0 := by
    have h := congrArg (fun M : Square n => M * v)
      (recC2 n an ct ad t1 t2 r han hct had hb1 hb2 hr hca hc1 hc2 ha1 ha2 h12 hr1 hr2 hra)
    simp only [Matrix.mul_assoc, Matrix.zero_mul] at h
    rwa [hvr] at h
  have hbody : bodyM n an ct ad
      * (uc_eval (BaseUCom.X r : BaseUCom n)
          * (bodyM n an ct ad * (wD n ct ad t1 t2 * v)))
        = uc_eval (BaseUCom.X r : BaseUCom n) * (wD n ct ad t1 t2 * v) := by
    have h := congrArg (fun M : Square n => M * (wD n ct ad t1 t2 * v))
      (recC5 n an ct ad r han hct had hr hca hcn hdn hra hrc hrd)
    simpa only [Matrix.mul_assoc] using h
  show c_eval (Com.useq (Com.meas an (Com.embedU (BaseUCom.X r)) Com.cskip)
        (Com.meas r (bodyCom n an ct ad) Com.cskip))
      (c_eval (Com.embedU (BaseUCom.H an))
        ((vU2 n an ct ad t1 t2 * v) * (vU2 n an ct ad t1 t2 * v)ᴴ)) = _
  rw [cEval_embedU_pure, FormalRV.Framework.BaseCom.c_eval_useq]
  rw [cEvalMeasPure1 n an, hP0, hP1, cEval_embedU_pure,
    FormalRV.Framework.BaseCom.c_eval_skip, Matrix.mul_smul]
  rw [cEvalMeasPure2 n r]
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    hR1, hQ1, hR0, hQ0]
  simp only [smul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [FormalRV.Framework.BaseCom.c_eval_skip, bodyCom_pure, Matrix.mul_smul, hbody]
  rw [outerSmul, outerSmul, hh_star, hh_sq, add_comm]

/-! ## §I ★★★★★★ THE WHOLE CHANNEL — `lkupC` IS THIS TERM -/

noncomputable def lkupCom : BaseCom 6 :=
  Com.useq (Com.embedU (BaseUCom.X 4))
    (Com.useq (Com.embedU (FormalRV.BQAlgo.Gate.toUCom 6 (Gate.CCX 4 0 1)))
      (Com.useq (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT 1 3))) Com.cskip)
        (Com.useq (Com.embedU (BaseUCom.CNOT 4 1))
          (Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) (Com.embedU (BaseUCom.CNOT 1 2)))
            (Com.useq (Com.embedU (BaseUCom.CNOT 4 1)) (blockCom 6 1 4 0 5))))))

/-- ★★★★★★ **THE LOWERING IS THIS TERM** — `rfl` against `lkupC`. -/
theorem lkupCom_pin : lkupC = lkupCom := rfl

/-- ★★★★★★★ **THE RUN OF THE WHOLE PROGRAM** — two equal-weight branches over the ONE record
    wire `5`, over the common core `wD ∘ X(ctlW)`. -/
theorem lkup_run (v : Matrix (Fin (2 ^ 6)) (Fin 1) ℂ)
    (hv1 : BaseUCom.proj 1 6 false * v = v) (hv5 : BaseUCom.proj 5 6 false * v = v) :
    c_eval lkupCom (v * vᴴ)
      = branchSum 6 (allMasks [5])
          ((2 : ℂ)⁻¹ • ((wD 6 4 0 3 2 * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v))
              * (wD 6 4 0 3 2 * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v))ᴴ)) := by
  have S1 : BaseUCom.proj 1 6 false * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v)
      = uc_eval (BaseUCom.X 4 : BaseUCom 6) * v :=
    suppPush 6 1 _ _ (PR_X 6 1 4 (by norm_num)) hv1
  have S5 : BaseUCom.proj 5 6 false * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v)
      = uc_eval (BaseUCom.X 4 : BaseUCom 6) * v :=
    suppPush 6 5 _ _ (PR_X 6 5 4 (by norm_num)) hv5
  have hv : uc_eval (BaseUCom.CNOT 4 1 : BaseUCom 6)
      * (uc_eval (BaseUCom.CNOT 1 2 : BaseUCom 6)
        * (uc_eval (BaseUCom.CNOT 4 1 : BaseUCom 6)
          * (uc_eval (BaseUCom.CNOT 1 3 : BaseUCom 6)
            * (uc_eval (BaseUCom.CCX 4 0 1 : BaseUCom 6)
              * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v)))))
      = vU2 6 1 4 0 3 2 * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * v) := by
    simp only [vU2, Matrix.mul_assoc]
  show c_eval (blockCom 6 1 4 0 5)
      (c_eval (Com.embedU (BaseUCom.CNOT 4 1 : BaseUCom 6))
        (c_eval (Com.embedU (BaseUCom.CNOT 1 2 : BaseUCom 6))
          (c_eval (Com.embedU (BaseUCom.CNOT 4 1 : BaseUCom 6))
            (c_eval (Com.embedU (BaseUCom.CNOT 1 3 : BaseUCom 6))
              (c_eval (Com.embedU (BaseUCom.CCX 4 0 1 : BaseUCom 6))
                (c_eval (Com.embedU (BaseUCom.X 4 : BaseUCom 6)) (v * vᴴ))))))) = _
  rw [cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure, cEval_embedU_pure,
    cEval_embedU_pure, cEval_embedU_pure, hv]
  rw [block_run 6 1 4 0 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ S1 S5]
  rw [show allMasks [5] = [[], [5]] from rfl]
  simp only [branchSum_cons, branchSum_nil, flipBy_cons, flipBy_nil, add_zero,
    xConj_smul, xConj_pureV]

/-! ## §J THE SPEC — the two writers, off the parse -/

noncomputable def posBandL : Band :=
  Band.strided .q (.var "posBase")
    (.add (.var "posBase") (.mul (.var "posStride") (.var "W"))) (.var "posStride")

/-- ⚠ the `assumes` and the `ensures` differ in TWO places — the pos value AND the ctl bit
    (`|0⟩` vs `|1⟩`, the program's leading `X(ctlW)`).  Both are parameters here. -/
noncomputable def wrapWL (e : SExpr) (b : Bool) : Writer :=
  Writer.tensor
    (Writer.tensor
      (Writer.tensor
        (Writer.ketE (.var "k")
          (Band.range .q (.var "addrBase") (.add (.var "addrBase") (.var "d"))))
        (Writer.ketE e posBandL))
      (Writer.ketConst false
        (Band.range .q (.var "ancBase") (.add (.var "ancBase") (.var "d")))))
    (Writer.ketConst b (Band.one .q (.var "ctlW")))

noncomputable def preWL : Writer := wrapWL (.var "y") false

noncomputable def xorEL : SExpr :=
  SExpr.app "xorLow" [.var "W", .var "y", SExpr.idx "T" (.var "k")]

noncomputable def postWL : Writer := wrapWL xorEL true

theorem preKetL_pin :
    lkupPreKet = Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
      (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w preWL)) := rfl

theorem postKetL_pin :
    lkupKet = Ket.sum "k" (SExpr.pow (.lit 2) (.var "d"))
      (Ket.smul (SExpr.amp "α" (.var "k")) (Ket.w postWL)) := rfl

theorem preWL_isBasis : isBasisWriter preWL = true := rfl
theorem postWL_isBasis : isBasisWriter postWL = true := rfl

/-! ### the `toVec` normal forms -/

theorem nKL (jy : Nat) (g : ℕ → ℂ) :
    toN (SExpr.evalF lkDefs 64 (ctxAtL jy g) ((SExpr.lit 2).pow (SExpr.var "d"))) = 2 := by
  simp [ctxAtL, ctxL, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI, two_pow_one]

noncomputable def cKL (jy : Nat) (g : ℕ → ℂ) (j : Nat) : Ctx :=
  (ctxAtL jy g).withVar "k" ((j : Nat) : ℂ)

theorem inVecL_nf (jy : Nat) (g : ℕ → ℂ) :
    inVecL jy g
      = ((List.range 2).map (fun j =>
          (SExpr.evalF lkDefs 64 (cKL jy g j) (SExpr.amp "α" (.var "k")) * 1)
            • f_to_vec 6 (basisOf lkDefs 64 (cKL jy g j) preWL (fun _ => false)))).sum := by
  rw [inVecL_eq, preKetL_pin]
  exact toVec_sumBasis lkDefs 64 (ctxAtL jy g) 6 "k" _ "α" _ preWL preWL_isBasis 2 (nKL jy g)

theorem outVecL_nf (jy : Nat) (g : ℕ → ℂ) :
    outVecL jy g
      = ((List.range 2).map (fun j =>
          (SExpr.evalF lkDefs 64 (cKL jy g j) (SExpr.amp "α" (.var "k")) * 1)
            • f_to_vec 6 (basisOf lkDefs 64 (cKL jy g j) postWL (fun _ => false)))).sum := by
  rw [outVecL, postKetL_pin]
  exact toVec_sumBasis lkDefs 64 (ctxAtL jy g) 6 "k" _ "α" _ postWL postWL_isBasis 2 (nKL jy g)

/-! ### the basis functions -/

theorem mul_map_sum (n : Nat) (U : Square n) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat),
      U * ((l.map (fun j => a j • f_to_vec n (F j))).sum)
        = (l.map (fun j => a j • (U * f_to_vec n (F j)))).sum
  | []     => by simp
  | j :: t => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul,
        mul_map_sum n U a F t]

/-- ★★★★★ **THE BASIS ASSIGNMENT A `wrapWL e b` WRITES, WIRE BY WIRE.**  The pos value stays an
    UNEVALUATED `e` and the ctl bit an unevaluated `b`, so this one lemma serves both sides. -/
theorem wrapWL_at (e : SExpr) (b : Bool) (jy : Nat) (g : ℕ → ℂ) (j : Nat) (i : Nat) :
    basisOf lkDefs 64 (cKL jy g j) (wrapWL e b) (fun _ => false) i
      = (if i = 0 then Nat.testBit j 0
         else if i = 2 then Nat.testBit (toN (SExpr.evalF lkDefs 64 (cKL jy g j) e)) 0
         else if i = 3 then Nat.testBit (toN (SExpr.evalF lkDefs 64 (cKL jy g j) e)) 1
         else if i = 4 then b
         else false) := by
  simp [wrapWL, posBandL, basisOf, cKL, ctxAtL, ctxL, Ctx.withVar, Band.wires,
    SExpr.evalF, Ctx.lookupVar, toN, toI, writeBits, setAt,
    List.range_succ, List.range_zero, List.zipIdx_nil, List.zipIdx_cons,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.append_nil]
  rcases Nat.lt_or_ge i 5 with h | h
  · interval_cases i <;> norm_num
  · have e0 : ¬ (i = 0) := by omega
    have e1 : ¬ (i = 1) := by omega
    have e2 : ¬ (i = 2) := by omega
    have e3 : ¬ (i = 3) := by omega
    have e4 : ¬ (i = 4) := by omega
    simp [e0, e1, e2, e3, e4]

/-- ★★★★★★ **`xorLow(W, y, T[k])` AT `d = 1, W = 2` IS THE NAT XOR `y ^^^ T[k]`**, evaluated off
    the parse (`find_xorLow`, `find_bit`), at every admitted `(y, k)`.  ⚠ `T` is NON-constant here
    (`T[k] = k+1`), so the two leaves really are different circuits.
    ⚠ the two `show ((2:ℂ) - 1) = 1` rewrites are what make the recursion terminate under `simp`:
    without them the `xorLow` unfolding never decides `2 - 1 - 1 = 0` and the goal grows a 64-deep
    `if`-tower (the failure recorded in `LookupD1.lean`'s closing note). -/
theorem xorValL (jy : Nat) (hjy : jy < 4) (g : ℕ → ℂ) (j : Nat) (hj : j < 2) :
    toN (SExpr.evalF lkDefs 64 (cKL jy g j) xorEL) = Nat.xor jy (j + 1) := by
  interval_cases jy <;> interval_cases j <;>
    simp [xorEL, cKL, ctxAtL, ctxL, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, Ctx.lookupArr,
      toN, toI, find_bit, find_xorLow, cmpHolds,
      show ((2:ℂ) - 1) = 1 from by norm_num,
      show ((1:ℂ) - 1) = 0 from by norm_num] <;>
    norm_num [Int.emod_def, show Nat.xor 0 0 = 0 from rfl, show Nat.xor 0 1 = 1 from rfl,
      show Nat.xor 1 0 = 1 from rfl, show Nat.xor 1 1 = 0 from rfl] <;> rfl

/-- ★★★★★★ **AND ON THE TWO POS WIRES IT IS THE ADDRESS-DEPENDENT WRITE** — wire `posBase`
    flips on `¬k`, wire `posBase+1` on `k`.  That asymmetry IS the lookup. -/
theorem posOutL (jy : Nat) (hjy : jy < 4) (g : ℕ → ℂ) (j : Nat) (hj : j < 2) :
    Nat.testBit (toN (SExpr.evalF lkDefs 64 (cKL jy g j) xorEL)) 0
        = xor (Nat.testBit jy 0) (!(Nat.testBit j 0))
      ∧ Nat.testBit (toN (SExpr.evalF lkDefs 64 (cKL jy g j) xorEL)) 1
        = xor (Nat.testBit jy 1) (Nat.testBit j 0) := by
  rw [xorValL jy hjy g j hj]
  interval_cases jy <;> interval_cases j <;> decide

theorem yValL (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    toN (SExpr.evalF lkDefs 64 (cKL jy g j) (SExpr.var "y")) = jy := by
  simp [cKL, ctxAtL, ctxL, Ctx.withVar, SExpr.evalF, Ctx.lookupVar, toN, toI]

/-- ★★★★★★ **THE `ensures` BASIS ASSIGNMENT IS THE `assumes` ONE WITH `X(ctlW)` THEN `wD`
    APPLIED** — the exact composite the program lowers to. -/
theorem basis_relL (jy : Nat) (hjy : jy < 4) (g : ℕ → ℂ) (j : Nat) (hj : j < 2) (i : Nat) :
    basisOf lkDefs 64 (cKL jy g j) postWL (fun _ => false) i
      = dataF 4 0 3 2
          (update (basisOf lkDefs 64 (cKL jy g j) preWL (fun _ => false)) 4
            (!(basisOf lkDefs 64 (cKL jy g j) preWL (fun _ => false)) 4)) i := by
  obtain ⟨hb0, hb1⟩ := posOutL jy hjy g j hj
  simp only [preWL, postWL, dataF, update, wrapWL_at, yValL, hb0, hb1]
  rcases Nat.lt_or_ge i 5 with h | h
  · interval_cases i <;> simp
  · have e0 : ¬ (i = 0) := by omega
    have e1 : ¬ (i = 1) := by omega
    have e2 : ¬ (i = 2) := by omega
    have e3 : ¬ (i = 3) := by omega
    have e4 : ¬ (i = 4) := by omega
    simp [e0, e1, e2, e3, e4]

/-- ★★★★★★★ **THE `ensures` STATE IS THE PROGRAM'S DATA UNITARY APPLIED TO THE `assumes` STATE.** -/
theorem outVecL_is_wD (jy : Nat) (hjy : jy < 4) (g : ℕ → ℂ) :
    outVecL jy g
      = wD 6 4 0 3 2 * (uc_eval (BaseUCom.X 4 : BaseUCom 6) * inVecL jy g) := by
  rw [inVecL_nf, outVecL_nf, mul_map_sum]
  simp only [f_to_vec_X_uc_eval 6 4 (by norm_num : (4:Nat) < 6)]
  rw [mul_map_sum]
  refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
  have hj2 : j < 2 := List.mem_range.mp hj
  rw [wD_basis 6 4 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact congrArg _ (f_to_vec_congr 6 _ _ (fun i _ => basis_relL jy hjy g j hj2 i))

/-! ### the support facts `lkup_run` needs -/

theorem proj_false_map (n w : Nat) (hw : w < n) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat), (∀ j ∈ l, F j w = false) →
      BaseUCom.proj w n false * ((l.map (fun j => a j • f_to_vec n (F j))).sum)
        = (l.map (fun j => a j • f_to_vec n (F j))).sum
  | [],     _ => by simp
  | j :: t, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [proj_false_on_f_to_vec n w hw (F j), h j (by simp),
        proj_false_map n w hw a F t (fun i hi => h i (by simp [hi]))]
      simp

theorem preAtL_false (jy : Nat) (g : ℕ → ℂ) (j w : Nat)
    (h0 : w ≠ 0) (h2 : w ≠ 2) (h3 : w ≠ 3) :
    basisOf lkDefs 64 (cKL jy g j) preWL (fun _ => false) w = false := by
  rw [preWL, wrapWL_at]
  simp [h0, h2, h3]

/-- ★★★★★ **THE `assumes` STATE IS CLEAN ON THE ANCILLA AND THE RECORD WIRE** — the hypothesis
    `lkup_run` needs, at both wires it needs it. -/
theorem inVecL_supp (jy : Nat) (g : ℕ → ℂ) (w : Nat) (hw : w < 6)
    (h0 : w ≠ 0) (h2 : w ≠ 2) (h3 : w ≠ 3) :
    BaseUCom.proj w 6 false * inVecL jy g = inVecL jy g := by
  rw [inVecL_nf]
  exact proj_false_map 6 w hw _ _ _ (fun j _ => preAtL_false jy g j w h0 h2 h3)

/-! ## §K ★★★★★★★ THE RESIDUAL IS DISCHARGED, AND THE ROW CLOSES -/

theorem lookupResidual_holds : lookupResidual := by
  unfold lookupResidual
  intro jy hjy g
  rw [lkupCom_pin,
    lkup_run (inVecL jy g)
      (inVecL_supp jy g 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (inVecL_supp jy g 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    outVecL_is_wD jy hjy g]

/-- ★★★★★★★ **THE `lookup` ROW AT `d = 1`.**  `specTriple` at the program's own `Req`, the file's
    own `DefEnv`, the separated `d = 1` point (`LookupD1.lkup_requires_holds_at_the_point`), and
    the REAL lowering `lkupC` — with NO hypothesis.

    ⚠⚠ **DELIBERATELY *NOT* `lookup_correct`.**  `ctxL` pins `d = 1`, `W = 2`, `dim = 6` and the
    table `T[k] = k+1`.  Every `<block>_correct` in this corpus is GENERIC over `c : Ctx`, `dim`
    and the block's parameters; `survey_basis_rows.py` keys on the stem and would count this as
    equal to those.  ⇒ the ledger does NOT move until this is generic in `d`, `W` and `T`. -/
theorem lookup_row_at_d1 : specTriple lkLookupReq lkDefs 64 ctxL 6 lkupC :=
  lookup_row_of_residual lookupResidual_holds

/-! ## §L ★ CONTROLS — the row is NOT about a trivial channel

⚠ `lookupResidual_holds` is an EQUATION that is proved, not a hypothesis, so it cannot be vacuous
in the `unsatisfiable-hypothesis-passes-every-gate` sense.  The risk that remains is that the row
is about a channel that does nothing.  Both halves of "it does something" are below. -/

/-- ★★ **THE WRITE IS ADDRESS-DEPENDENT.**  With the control at `|1⟩`: address `0` flips pos wire
    `posBase = 2` and leaves `3`; address `1` does the opposite.  A CONSTANT table cannot do this,
    and it is exactly what `SegCohD2Run` (which runs at `T ≡ 1`) never exercises. -/
theorem lkup_write_is_address_dependent :
    (dataF 4 0 3 2 (fun w => w == 4) 2 = true ∧ dataF 4 0 3 2 (fun w => w == 4) 3 = false)
      ∧ (dataF 4 0 3 2 (fun w => w == 4 || w == 0) 2 = false
         ∧ dataF 4 0 3 2 (fun w => w == 4 || w == 0) 3 = true) := by decide

theorem proj_true_map (n w : Nat) (hw : w < n) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat), (∀ j ∈ l, F j w = true) →
      BaseUCom.proj w n true * ((l.map (fun j => a j • f_to_vec n (F j))).sum)
        = (l.map (fun j => a j • f_to_vec n (F j))).sum
  | [],     _ => by simp
  | j :: t, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [proj_true_on_f_to_vec n w hw (F j), h j (by simp),
        proj_true_map n w hw a F t (fun i hi => h i (by simp [hi]))]
      simp

theorem postAtL_ctl (jy : Nat) (g : ℕ → ℂ) (j : Nat) :
    basisOf lkDefs 64 (cKL jy g j) postWL (fun _ => false) 4 = true := by
  rw [postWL, wrapWL_at]; simp

theorem outVecL_supp_ctl (jy : Nat) (g : ℕ → ℂ) :
    BaseUCom.proj 4 6 true * outVecL jy g = outVecL jy g := by
  rw [outVecL_nf]
  exact proj_true_map 6 4 (by norm_num) _ _ _ (fun j _ => postAtL_ctl jy g j)

theorem inVecL_supp_ctl (jy : Nat) (g : ℕ → ℂ) :
    BaseUCom.proj 4 6 false * inVecL jy g = inVecL jy g :=
  inVecL_supp jy g 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem projFT (n w : Nat) : BaseUCom.proj w n false * BaseUCom.proj w n true = 0 := by
  rw [proj_eq_pad, proj_eq_pad, pad_u_mul_pad_u]
  show pad_u n w (proj0 * proj1) = 0
  rw [proj0_mul_proj1, pad_u_zero]

/-- ★★ **THE PROGRAM'S LEADING `X(ctlW)` IS OBSERVABLE** — the `ensures` state is NOT the
    `assumes` state, so `lookup_row_at_d1` is not a theorem about the identity channel. -/
theorem lkup_flips_the_control (g : ℕ → ℂ) (hg : g 0 ≠ 0) : outVecL 0 g ≠ inVecL 0 g := by
  intro hcon
  have hA : BaseUCom.proj 4 6 true * inVecL 0 g = inVecL 0 g := by
    rw [← hcon]; exact outVecL_supp_ctl 0 g
  have hz : inVecL 0 g = 0 := by
    have hsplit : inVecL 0 g
        = BaseUCom.proj 4 6 false * (BaseUCom.proj 4 6 true * inVecL 0 g) := by
      rw [hA, inVecL_supp_ctl 0 g]
    rw [hsplit, ← Matrix.mul_assoc, projFT, Matrix.zero_mul]
  have e := inVecL_jy0_entry g
  rw [hz] at e
  exact hg (by simpa using e.symm)

theorem lkup_flips_the_control_witness : outVecL 0 (fun _ => 1) ≠ inVecL 0 (fun _ => 1) :=
  lkup_flips_the_control _ one_ne_zero

/-! ## §M ★★★★★★ WHAT GENERALISING COSTS — MEASURED, NOT GUESSED

★ **THE LAYOUT HALF IS ALREADY GENERIC.**  Read the statements of §A–§H: `dataF`, `wD`, `wD_basis`,
`vU2`, `vU2_basis`, `bodyM`, `bodyM_basis`, `branch0`, `branch1`, `recC1`–`recC5`, `bodyCom`,
`blockCom` and `block_run` are universally quantified over the width `n` AND over the six wire
indices `an, ct, ad, t1, t2, r`, with side conditions that are only `< n` and pairwise
distinctness — exactly what `lookup`'s own `requires` supplies (`addrBase + d ≤ ancBase`,
`ancBase + d ≤ posBase`, `posBase + posStride*W ≤ ctlW`, `ctlW < dim`, `ctlW + 2^d ≤ dim`).
**No numeral appears before §I.**  So `addrBase, ancBase, posBase, posStride, ctlW, dim` cost
nothing to generalise; `block_run_at_another_layout` below fires the same lemma at `dim = 12` and
a disjoint wire assignment, so this is a checked claim and not a reading of the source.

⇒ **THE THREE THINGS THAT ARE NOT GENERIC, IN INCREASING COST:**

1. **`d`** — at `d = 1` the recursion is ONE block; at depth `d` it is a `2^d − 1`-node binary
   tree of them and the record band is `2^d − 1` wires wide, so `allMasks` has `2^(2^d−1)`
   branches.  MEASURED on `lkProgC` itself at the non-constant table `T[k] = k+1`
   (`lkup_fuel_and_band_grow_with_d`, plus `#eval` at `d = 3`):
   record band `[5]` / `[7,8,9]` / `[9,10,11,12,13,14,15]` at `d = 1,2,3`.
   `SegCohD2Run` already shows the shape of the answer: instantiate `block_run` once
   per node and fold with `branchSum_allMasks_cons`.  That is bookkeeping, not new mathematics —
   but it is bookkeeping that must be done by INDUCTION on `d`, and see (3).

2. **`W` and the TABLE `T`** — the recursion's base case is
   `for 0 ≤ j < W: if (T[tOff+base] >> W−1−j) % 2 = 1: CX(ctlW, …)`.
   The `if` is a `GPred` on the BITS of the table entry, so **the circuit's SHAPE is a function of
   `T`**, and `elabAt` cannot produce a ground term at a symbolic `T` at all.  Generic `W`/`T`
   therefore does not mean "a harder proof of the same lemma": `wD` stops being a fixed
   three-gate product and becomes a `wordPop(W, T[k])`-long fold, and `wD_basis` becomes an
   induction over bit positions whose spec-side partner is the `xorLow` recursion (`xorValL` is
   the `W = 2` instance of exactly that induction, done by `interval_cases`).
   **This is the real blocker, and it is structural, not effort.**

3. **THE FUEL** — `lkupC` is `((elabAt lkGadgets aenvL 16 envL lkProgC).toBaseCom …).get h` with
   `h` a `rfl`-proof of `isSome`.  `16` is a NUMERAL (`elabat-fuel-must-be-a-numeral`); the ground
   fuel is MEASURED to be exactly `6d + 10` — 16 / 22 / 28 at `d = 1,2,3` — so at symbolic `d`
   `elabAt` no longer reduces and even STATING the generic row needs (i) a fuel-monotonicity step
   and (ii) totality of `toBaseCom` proved by induction rather than by `rfl`.  `Elab.lean` §7b has
   the monotonicity; the totality induction does not exist.

⇒ the cheapest genuine strengthening from here is **`d = 1`, `W = 2`, `T = [1,2]`, LAYOUT
GENERIC** — a new `lookupResidual`-shaped `Prop` over a symbolic `envL`/`ctxL` pair.  §A–§H are
already the whole proof of it; only §I–§K would be re-run.  It would still NOT be
`lookup_correct`, because `d` is what the ledger keys on. -/

/-- the `d = 2` layout of the same PROGRAM (`ctlW = 6`, `dim = 10`, records `[7,8,9]`). -/
def envL2 : VarEnv :=
  [("d", 2), ("W", 2), ("addrBase", 0), ("ancBase", 2), ("posBase", 4), ("posStride", 1),
   ("ctlW", 6)]

/-- ★★ **THE FUEL AND THE RECORD BAND BOTH GROW WITH `d`, MEASURED ON `lkProgC` ITSELF** at the
    NON-constant table.  Ground fuel `6d + 10` (16 at `d = 1` by `LookupD1.lkup_ground_fuel`,
    22 here, 28 at `d = 3` by `#eval`); record band `2^d − 1` wires (`[5]` / `[7,8,9]` /
    `[9,…,15]`).  This is the arithmetic behind blockers (1) and (3) above. -/
theorem lkup_fuel_and_band_grow_with_d :
    (isGround (elabAt lkGadgets aenvL 21 envL2 lkProgC) = false
        ∧ isGround (elabAt lkGadgets aenvL 22 envL2 lkProgC) = true)
      ∧ ListDriverLane.recLits (elabAt lkGadgets aenvL 22 envL2 lkProgC) = [7, 8, 9] :=
  ⟨⟨rfl, rfl⟩, by decide⟩

/-- ★ **THE BLOCK MACHINERY IS LAYOUT-GENERIC — DEMONSTRATED, NOT ASSERTED.**  The same
    `block_run` at `dim = 12`, `an = 7`, `ct = 9`, `ad = 3`, targets `5` and `2`, record `11`. -/
theorem block_run_at_another_layout (v : Matrix (Fin (2 ^ 12)) (Fin 1) ℂ)
    (hva : BaseUCom.proj 7 12 false * v = v) (hvr : BaseUCom.proj 11 12 false * v = v) :
    c_eval (blockCom 12 7 9 3 11)
        ((vU2 12 7 9 3 5 2 * v) * (vU2 12 7 9 3 5 2 * v)ᴴ)
      = (2 : ℂ)⁻¹ • ((wD 12 9 3 5 2 * v) * (wD 12 9 3 5 2 * v)ᴴ)
        + (2 : ℂ)⁻¹ • ((uc_eval (BaseUCom.X 11 : BaseUCom 12) * (wD 12 9 3 5 2 * v))
            * (uc_eval (BaseUCom.X 11 : BaseUCom 12) * (wD 12 9 3 5 2 * v))ᴴ) :=
  block_run 12 7 9 3 5 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) v hva hvr

#print axioms wD_basis
#print axioms vU2_basis
#print axioms bodyM_basis
#print axioms branch0
#print axioms branch1
#print axioms recC1
#print axioms recC2
#print axioms recC3
#print axioms recC4
#print axioms recC5
#print axioms block_run
#print axioms lkupCom_pin
#print axioms lkup_run
#print axioms preKetL_pin
#print axioms postKetL_pin
#print axioms nKL
#print axioms inVecL_nf
#print axioms outVecL_nf
#print axioms wrapWL_at
#print axioms xorValL
#print axioms posOutL
#print axioms basis_relL
#print axioms outVecL_is_wD
#print axioms inVecL_supp
#print axioms lookupResidual_holds
#print axioms lookup_row_at_d1
#print axioms lkup_write_is_address_dependent
#print axioms lkup_flips_the_control
#print axioms lkup_flips_the_control_witness
#print axioms lkup_fuel_and_band_grow_with_d
#print axioms block_run_at_another_layout

end FormalRV.Examples.Lookup.LookupD1Run
