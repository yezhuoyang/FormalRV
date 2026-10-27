import FormalRV.Examples.Lookup.SegCohLowering
import FormalRV.Examples.Lookup.SegCohCtxCongr
import FormalRV.Examples.Lookup.RealiserGeneric

/-!
# Segment-coherent lookup rows at a symbolic depth and an arbitrary table

This module assembles the `Lookup.prog` rows of the segment-coherent unary QROM at a symbolic depth `d`
and an arbitrary Nat-valued table. It elaborates the table loop's leaf to a fold with one `CX` per set bit
of the row (`segLeaf_elab_gen`), lowers `segChanG` with no hypothesis on the table (`segB_lowering_gen`),
and shows that the realiser moves each address term by its own table row (`QopG_term`). At the packed
layout it proves the three rows `unaryQROMSegCoh_row_generic_at_packed_layout`,
`unaryQROMCoh_row_generic_at_packed_layout` and `lookup_row_generic_at_packed_layout`, binds them to the
corpus requirements with `qparmspec_def` pins, and instantiates them at a non-constant table
(`all_three_rows_at_a_nonconstant_table`).
-/

open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.Examples.Lookup.SegCohAssemble

open FormalRV.Examples.Lookup
open FormalRV.Examples.Lookup.ListDriver FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.ListDriverLane
open FormalRV.Examples.Lookup.SegCohGeneric FormalRV.QParamSpec.Basis
open FormalRV.Examples.Lookup.SegCohNonConst
open FormalRV.Examples.Lookup.SegCohLowering
open FormalRV.Examples.Lookup.SegCohSpecSide
open FormalRV.Examples.Lookup.RealiserGeneric
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_skip)
open FormalRV.SQIRPort (matrix_eq_of_f_to_vec_action f_to_vec_congr)
open Matrix

/-! ## §1 THE LEAF AT AN ARBITRARY TABLE

`SegCohLowering` §2 elaborates the `d = 0` table loop under `T[tOff+base] = 1`, where the loop
emits ONE `CX`.  Everything below drops that hypothesis: at an arbitrary row the loop emits a
`CX` per SET BIT, and the result is a fold rather than a gate. -/

/-- the target wire trip `m` of the `for 0 ≤ j < W` loop writes, exactly as the parse spells it. -/
def leafTgt (posB posS segL segS m : Nat) : Nat :=
  posB + segS * (m / segL) + posS * (m % segL)

/-- **ONE TRIP OF THE TABLE LOOP AT AN ARBITRARY TABLE.**  No `T ≡ 1`: trip `k` emits a
    `CX` exactly when bit `W-1-k` of the row is set. -/
theorem segLeafCell_elab_gen (genv : GadgetEnv)
    (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f k : Nat) :
    elabAt genv aenv (f + 2) (("j", 0 + k) :: env)
        (segLeafCell W posB posS segL segS ctl base tOff)
      = (if Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k)
         then Circ.CX (.lit ctl) (.lit (leafTgt posB posS segL segS (W - 1 - k)))
         else Circ.skip) := by
  have hbit : GExpr.eval (("j", 0 + k) :: env) aenv
      (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j")) = W - 1 - k := by
    show W - 1 - (0 + k) = W - 1 - k
    omega
  have hrow : GExpr.eval (("j", 0 + k) :: env) aenv
      (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base)))
      = arrAt aenv "T" (tOff + base) := rfl
  have hp : GPred.eval (("j", 0 + k) :: env) aenv
      (GPred.testBit (.idx "T" ((GExpr.lit tOff).add (.lit base)))
        (((GExpr.lit W).sub (.lit 1)).sub (.var "j")))
      = Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k) := by
    show Nat.testBit (GExpr.eval (("j", 0 + k) :: env) aenv
      (GExpr.idx "T" ((GExpr.lit tOff).add (GExpr.lit base))))
      (GExpr.eval (("j", 0 + k) :: env) aenv
        (((GExpr.lit W).sub (GExpr.lit 1)).sub (GExpr.var "j"))) = _
    rw [hrow, hbit]
  by_cases hb : Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k)
  · rw [segLeafCell, elab_ite_true _ _ _ _ (by rw [hp, hb]), if_pos hb, elab_CX]
    congr 1
    show GExpr.lit ((posB + segS * ((W - 1 - (0 + k)) / segL))
        + posS * ((W - 1 - (0 + k)) % segL)) = GExpr.lit (leafTgt posB posS segL segS (W - 1 - k))
    rw [show W - 1 - (0 + k) = W - 1 - k from by omega]
    rfl
  · rw [segLeafCell, elab_ite_false _ _ _ _ (by rw [hp]; exact Bool.eq_false_iff.mpr hb),
      if_neg hb, elab_skip]

/-- **THE LEAF ELABORATES TO THE FOLD, AT AN ARBITRARY TABLE.** -/
theorem segLeaf_elab_gen (genv : GadgetEnv)
    (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f : Nat) :
    elabAt genv aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff)
      = unrollAsc (fun k =>
          if Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k)
          then Circ.CX (.lit ctl) (.lit (leafTgt posB posS segL segS (W - 1 - k)))
          else Circ.skip) W := by
  rw [segLeaf, elab_forRange]
  show unrollAsc (fun k => elabAt genv aenv (f + 2) (("j", 0 + k) :: env) _) (W - 0) = _
  rw [Nat.sub_zero]
  exact unrollAsc_congr W (fun k _ =>
    segLeafCell_elab_gen genv W posB posS segL segS ctl base tOff env aenv f k)

theorem segLeaf_ground_gen (genv : GadgetEnv)
    (W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) (f : Nat) :
    isGround (elabAt genv aenv (f + 3) env (segLeaf W posB posS segL segS ctl base tOff))
      = true := by
  rw [segLeaf_elab_gen genv W posB posS segL segS ctl base tOff env aenv f]
  refine isGround_unrollAsc (fun k => ?_) W
  by_cases h : Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k)
  · rw [if_pos h]; rfl
  · rw [if_neg h]; rfl

/-! ### §1b THE LEAF AS A `BaseCom`, AND AS A MATRIX -/

/-- the leaf channel at an arbitrary row `z`: the `CX`s the loop emits, LEFT-nested exactly as
    `unrollAsc` builds them, with a `Com.cskip` on every clear bit. -/
noncomputable def leafComG (dim W posB posS segL segS ctl z : Nat) : Nat → BaseCom dim
  | 0     => Com.cskip
  | k + 1 =>
      Com.useq (leafComG dim W posB posS segL segS ctl z k)
        (if Nat.testBit z (W - 1 - k)
         then Com.embedU (BaseUCom.CNOT ctl (leafTgt posB posS segL segS (W - 1 - k)))
         else Com.cskip)

/-- …and the unitary it implements. -/
noncomputable def leafMatG (dim W posB posS segL segS ctl z : Nat) : Nat → Square dim
  | 0     => 1
  | k + 1 =>
      (if Nat.testBit z (W - 1 - k)
       then uc_eval (BaseUCom.CNOT ctl (leafTgt posB posS segL segS (W - 1 - k)) : BaseUCom dim)
       else 1) * leafMatG dim W posB posS segL segS ctl z k

/-- **THE LOWERING OF THE UNROLLED LEAF IS `leafComG`** — total at every table. -/
theorem leafComG_toBaseCom (dim W posB posS segL segS ctl base tOff : Nat) (env : VarEnv)
    (aenv : ArrEnv) :
    ∀ n : Nat,
      (unrollAsc (fun k =>
          if Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - k)
          then Circ.CX (.lit ctl) (.lit (leafTgt posB posS segL segS (W - 1 - k)))
          else Circ.skip) n).toBaseCom aenv dim env 0
        = some (leafComG dim W posB posS segL segS ctl (arrAt aenv "T" (tOff + base)) n)
  | 0     => rfl
  | n + 1 => by
      rw [unrollAsc_succ]
      refine toBaseCom_seq_some aenv dim env 0 _ _ _ _
        (leafComG_toBaseCom dim W posB posS segL segS ctl base tOff env aenv n) ?_
      by_cases hb : Nat.testBit (arrAt aenv "T" (tOff + base)) (W - 1 - n)
      · rw [if_pos hb, if_pos hb]
        exact toBaseCom_CX aenv dim env _ _
      · rw [if_neg hb, if_neg hb]
        rfl

/-- **THE LEAF IS PURE** — the useq chain conjugates by `leafMatG`. -/
theorem leafComG_pure (dim W posB posS segL segS ctl z : Nat) :
    ∀ (n : Nat) (x : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ),
      c_eval (leafComG dim W posB posS segL segS ctl z n) (x * xᴴ)
        = (leafMatG dim W posB posS segL segS ctl z n * x)
            * (leafMatG dim W posB posS segL segS ctl z n * x)ᴴ
  | 0,     x => by
      show c_eval (Com.cskip : BaseCom dim) (x * xᴴ) = _
      rw [c_eval_skip, leafMatG, Matrix.one_mul]
  | n + 1, x => by
      show c_eval (Com.useq _ _) (x * xᴴ) = _
      rw [c_eval_useq, leafComG_pure dim W posB posS segL segS ctl z n x, leafMatG]
      by_cases hb : Nat.testBit z (W - 1 - n)
      · rw [if_pos hb, if_pos hb]
        show c_eval (Com.embedU _) _ = _
        rw [cEval_embedU_pureg]
        simp only [Matrix.mul_assoc]
      · rw [if_neg hb, if_neg hb, c_eval_skip, Matrix.one_mul]



theorem leafComG_zero (dim W posB posS segL segS ctl z : Nat) :
    leafComG dim W posB posS segL segS ctl z 0 = (Com.cskip : BaseCom dim) := rfl

theorem leafComG_succ (dim W posB posS segL segS ctl z k : Nat) :
    leafComG dim W posB posS segL segS ctl z (k + 1)
      = Com.useq (leafComG dim W posB posS segL segS ctl z k)
          (if Nat.testBit z (W - 1 - k)
           then Com.embedU (BaseUCom.CNOT ctl (leafTgt posB posS segL segS (W - 1 - k)))
           else Com.cskip) := rfl

theorem leafMatG_zero (dim W posB posS segL segS ctl z : Nat) :
    leafMatG dim W posB posS segL segS ctl z 0 = (1 : Square dim) := rfl

theorem leafMatG_succ (dim W posB posS segL segS ctl z k : Nat) :
    leafMatG dim W posB posS segL segS ctl z (k + 1)
      = (if Nat.testBit z (W - 1 - k)
         then uc_eval (BaseUCom.CNOT ctl (leafTgt posB posS segL segS (W - 1 - k)) : BaseUCom dim)
         else 1) * leafMatG dim W posB posS segL segS ctl z k := rfl

/-! ## §2 THE LOWERING AT AN ARBITRARY TABLE

`SegCohLowering.segB_lowering` carries `∀ k < 2^d . T[tOff+base+k] = 1` because `segChan`'s leaf
is a SINGLE `CX`.  `segChanG`'s leaf is a parameter, so the hypothesis disappears entirely:
what follows has NO hypothesis at all, on the table or on `W`. -/

/-- the leaf FAMILY the general lowering produces: at control `ct'` and word base `wb'`, the fold
    of `CX`s the bits of the row `T[wb']` name. -/
noncomputable def leafFam (dim W posB posS segL segS : Nat) (aenv : ArrEnv) :
    Nat → Nat → BaseCom dim :=
  fun ct' wb' => leafComG dim W posB posS segL segS ct' (arrAt aenv "T" wb') W

theorem segB_lowering_gen (d : Nat) :
    ∀ (W addrB ancB posB posS segL segS ct base tOff cb dim : Nat) (env : VarEnv) (aenv : ArrEnv),
      isGround (elabAt lkGadgets aenv (6 * d + 7) env
          (segB d W addrB ancB posB posS segL segS ct base tOff cb)) = true
        ∧ ∃ C : BaseCom dim,
            (elabAt lkGadgets aenv (6 * d + 7) env
                (segB d W addrB ancB posB posS segL segS ct base tOff cb)).toBaseCom aenv dim env 0
              = some C
            ∧ ∀ ρ, c_eval C ρ
                = c_eval (segChanG dim addrB ancB (leafFam dim W posB posS segL segS aenv)
                    d ct cb (tOff + base)) ρ := by
  induction d with
  | zero =>
      intro W addrB ancB posB posS segL segS ct base tOff cb dim env aenv
      have key : elabAt lkGadgets aenv (6 * 0 + 7) env
            (segB 0 W addrB ancB posB posS segL segS ct base tOff cb)
          = elabAt lkGadgets aenv (3 + 3) env (segLeaf W posB posS segL segS ct base tOff) :=
        segB_zero_elab 3 W addrB ancB posB posS segL segS ct base tOff cb env aenv
      have hgl : isGround (elabAt lkGadgets aenv (3 + 3) env
          (segLeaf W posB posS segL segS ct base tOff)) = true :=
        segLeaf_ground_gen lkGadgets W posB posS segL segS ct base tOff env aenv 3
      refine ⟨by rw [key]; exact hgl,
        leafComG dim W posB posS segL segS ct (arrAt aenv "T" (tOff + base)) W, ?_,
        fun ρ => rfl⟩
      rw [key, segLeaf_elab_gen lkGadgets W posB posS segL segS ct base tOff env aenv 3]
      exact leafComG_toBaseCom dim W posB posS segL segS ct base tOff env aenv W
  | succ d ih =>
      intro W addrB ancB posB posS segL segS ct base tOff cb dim env aenv
      obtain ⟨hg1, C1, hC1, hCe1⟩ := ih W addrB ancB posB posS segL segS (ancB + d)
        (base + 2 ^ d) tOff cb dim env aenv
      obtain ⟨hg2, C2, hC2, hCe2⟩ := ih W addrB ancB posB posS segL segS (ancB + d)
        base tOff (cb + 2 ^ d - 1) dim env aenv
      have harith : tOff + (base + 2 ^ d) = (tOff + base) + 2 ^ d := by omega
      rw [harith] at hCe1
      have hraise : elabAt lkGadgets aenv (6 * d + 9) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb)
          = elabAt lkGadgets aenv (6 * d + 7) env
            (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb) :=
        elab_ge_of_ground lkGadgets aenv (6 * d + 7) _ env hg1 (6 * d + 9) (by omega)
      have key : elabAt lkGadgets aenv (6 * (d + 1) + 7) env
            (segB (d + 1) W addrB ancB posB posS segL segS ct base tOff cb)
          = segElabStep d addrB ancB ct cb
              (elabAt lkGadgets aenv (6 * d + 9) env
                (segB d W addrB ancB posB posS segL segS (ancB + d) (base + 2 ^ d) tOff cb))
              (elabAt lkGadgets aenv (6 * d + 7) env
                (segB d W addrB ancB posB posS segL segS (ancB + d) base tOff
                  (cb + 2 ^ d - 1))) :=
        segB_succ_elab (6 * d) d W addrB ancB posB posS segL segS ct base tOff cb env aenv
      rw [key, hraise]
      refine ⟨segElabStep_ground d addrB ancB ct cb _ _ hg1 hg2, _,
        segElabStep_toBaseCom aenv dim env d addrB ancB ct cb _ _ C1 C2 hC1 hC2, ?_⟩
      intro ρ
      rw [segChanG_succ]
      simp only [FormalRV.Framework.BaseCom.c_eval_useq, hCe1, hCe2]

/-- **RESIDUAL 1 AT A SYMBOLIC `d` *AND* AN ARBITRARY TABLE.**  Same shape as
    `SegCohLowering.segChan_is_the_lowering_at_generic`, with the `T ≡ 1` hypothesis GONE and
    `segChan` replaced by `segChanG` at the leaf family the loop actually emits. -/
theorem segChanG_is_the_lowering_at_generic (aenv : ArrEnv) (extra : VarEnv)
    (d W addrB ancB posB posS segL segS ct base tOff cb dim : Nat) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets aenv (6 * d + 7)
          (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb)
          lkSegBody).toBaseCom aenv dim
          (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb) 0 = some C
        ∧ ∀ ρ : DensityMat dim, c_eval C ρ
            = c_eval (segChanG dim addrB ancB (leafFam dim W posB posS segL segS aenv)
                d ct cb (tOff + base)) ρ := by
  obtain ⟨-, C, hC, hCe⟩ := segB_lowering_gen d W addrB ancB posB posS segL segS ct base tOff cb
    dim (segEnv extra d W addrB ancB posB posS segL segS ct base tOff cb) aenv
  exact ⟨C, by rw [lkSegBody_elab_eq_segB]; exact hC, hCe⟩

/-! ## §3 THE LEAF'S MATRIX **IS** THE FOLD, AND THE FOLD **IS** THE REALISER -/

theorem leafMatG_basis (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hpos : posB + W ≤ dim)
    (hne : ¬(posB ≤ ctl ∧ ctl < posB + W))
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m) :
    ∀ n, n ≤ W → ∀ f : BasisFn,
      leafMatG dim W posB posS segL segS ctl z n * f_to_vec dim f
        = f_to_vec dim (fun w => if (posB ≤ w ∧ w < posB + W)
                                      ∧ W - n ≤ w - posB ∧ Nat.testBit z (w - posB)
                                  then xor (f w) (f ctl) else f w) := by
  intro n
  induction n with
  | zero =>
      intro _ f
      rw [leafMatG_zero, Matrix.one_mul]
      exact f_to_vec_congr dim _ _ (fun i _ => by
        rw [if_neg (by rintro ⟨⟨h1, h2⟩, h3, -⟩; omega)])
  | succ n ih =>
      intro hn f
      have hIH := ih (by omega) f
      have hm : W - 1 - n < W := by omega
      have htg : leafTgt posB posS segL segS (W - 1 - n) = posB + (W - 1 - n) := htgt _ hm
      set gm : BasisFn := fun w => if (posB ≤ w ∧ w < posB + W)
                                        ∧ W - n ≤ w - posB ∧ Nat.testBit z (w - posB)
                                    then xor (f w) (f ctl) else f w with hgm
      have hgctl : gm ctl = f ctl := by
        simp only [hgm]; rw [if_neg (fun hc => hne hc.1)]
      have hgtgt : gm (posB + (W - 1 - n)) = f (posB + (W - 1 - n)) := by
        simp only [hgm]; rw [if_neg (by rintro ⟨-, h3, -⟩; omega)]
      rw [leafMatG_succ, Matrix.mul_assoc, hIH, htg]
      by_cases hb : Nat.testBit z (W - 1 - n)
      · rw [if_pos hb,
          f_to_vec_CNOT_proved dim ctl (posB + (W - 1 - n)) gm hctl (by omega) (by omega)]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        by_cases hi : i = posB + (W - 1 - n)
        · subst hi
          rw [update_eq, hgctl, hgtgt,
            if_pos ⟨⟨by omega, by omega⟩, by omega, by
              rw [show posB + (W - 1 - n) - posB = W - 1 - n from by omega]; exact hb⟩]
        · rw [update_neq _ _ _ _ hi]
          simp only [hgm]
          by_cases hin : posB ≤ i ∧ i < posB + W
          · by_cases hbb : Nat.testBit z (i - posB)
            · by_cases hge : W - n ≤ i - posB
              · rw [if_pos ⟨hin, hge, hbb⟩, if_pos ⟨hin, by omega, hbb⟩]
              · rw [if_neg (by rintro ⟨-, h, -⟩; omega), if_neg (by rintro ⟨-, h, -⟩; omega)]
            · rw [if_neg (by rintro ⟨-, -, h⟩; exact hbb h),
                if_neg (by rintro ⟨-, -, h⟩; exact hbb h)]
          · rw [if_neg (fun hc => hin hc.1), if_neg (fun hc => hin hc.1)]
      · rw [if_neg hb, Matrix.one_mul]
        refine f_to_vec_congr dim _ _ (fun i _ => ?_)
        simp only [hgm]
        by_cases hin : posB ≤ i ∧ i < posB + W
        · by_cases hbb : Nat.testBit z (i - posB)
          · have hne2 : i - posB ≠ W - 1 - n := by
              intro hc; rw [hc] at hbb; exact hb hbb
            by_cases hge : W - n ≤ i - posB
            · rw [if_pos ⟨hin, hge, hbb⟩, if_pos ⟨hin, by omega, hbb⟩]
            · rw [if_neg (by rintro ⟨-, h, -⟩; omega), if_neg (by rintro ⟨-, h, -⟩; omega)]
          · rw [if_neg (by rintro ⟨-, -, h⟩; exact hbb h),
              if_neg (by rintro ⟨-, -, h⟩; exact hbb h)]
        · rw [if_neg (fun hc => hin hc.1), if_neg (fun hc => hin hc.1)]

/-- **THE LEAF THE LOWERING EMITS IS `SegCohSpecSide.cxFold`** — the operator the SPEC side
    independently derived from the `ensures`. -/
theorem leafMatG_is_cxFold (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hpos : posB + W ≤ dim)
    (hne : ¬(posB ≤ ctl ∧ ctl < posB + W))
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m) :
    leafMatG dim W posB posS segL segS ctl z W
      = FormalRV.Examples.Lookup.SegCohSpecSide.cxFold dim ctl posB z W := by
  refine matrix_eq_of_f_to_vec_action _ _ (fun f => ?_)
  rw [leafMatG_basis dim W posB posS segL segS ctl z hctl hpos hne htgt W le_rfl f,
    FormalRV.Examples.Lookup.SegCohSpecSide.cxFold_basis dim ctl posB z hctl W hpos hne f]
  refine f_to_vec_congr dim _ _ (fun i _ => ?_)
  by_cases hin : (posB ≤ i ∧ i < posB + W) ∧ Nat.testBit z (i - posB)
  · rw [if_pos ⟨hin.1, by omega, hin.2⟩, if_pos hin]
  · rw [if_neg (fun hc => hin ⟨hc.1, hc.2.2⟩), if_neg hin]

/-- **…AND IT IS THE GENERIC REALISER `ctlMat` AT THE TABLE ROW `z`.**  This is the bridge
    the `RealiserFamily` file left open on the CIRCUIT side. -/
theorem leafMatG_is_ctlMat (dim W posB posS segL segS ctl z : Nat)
    (hctl : ctl < dim) (hpos : posB + W ≤ dim)
    (hne : ¬(posB ≤ ctl ∧ ctl < posB + W))
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m) :
    leafMatG dim W posB posS segL segS ctl z W = ctlMat dim ctl (xorBand posB W z) := by
  rw [leafMatG_is_cxFold dim W posB posS segL segS ctl z hctl hpos hne htgt,
    ctlMat_zero_is_cxFold dim ctl posB W z hctl hpos hne]

#print axioms segLeafCell_elab_gen
#print axioms segLeaf_elab_gen
#print axioms leafComG_toBaseCom
#print axioms leafComG_pure
#print axioms segB_lowering_gen
#print axioms segChanG_is_the_lowering_at_generic
#print axioms leafMatG_basis
#print axioms leafMatG_is_cxFold
#print axioms leafMatG_is_ctlMat



/-! ## §4 THE RUN AT A SYMBOLIC DEPTH AND AN ARBITRARY TABLE -/

/-- the leaf family, indexed by the table as a FUNCTION rather than by an `ArrEnv`. -/
noncomputable def leafFamT (dim W posB posS segL segS : Nat) (T : Nat → Nat) :
    Nat → Nat → BaseCom dim :=
  fun ct' wb' => leafComG dim W posB posS segL segS ct' (T wb') W

theorem leafFam_is_leafFamT (dim W posB posS segL segS : Nat) (aenv : ArrEnv) :
    leafFam dim W posB posS segL segS aenv
      = leafFamT dim W posB posS segL segS (arrAt aenv "T") := rfl

/-- **THE REALISER FAMILY, WITH THE DEPTH-0 SLOT THE LEAF'S OWN MATRIX.**  That choice is what
    makes `segChan_run_gen`'s `hleafPure` — which is quantified over EVERY `ct'`, with no layout
    hypothesis available — discharegable at all. -/
noncomputable def QopG (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat) :
    Nat → Nat → Nat → Square dim
  | 0,     ct', wb' => leafMatG dim W posB posS segL segS ct' (T wb') W
  | e + 1, ct', wb' => ctlMat dim ct' (wordMap addrB (tableWord posB W T) (e + 1) wb')

/-- …and on the register it IS the generic realiser at every depth. -/
theorem QopG_is_ctlMat (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hpos : posB + W ≤ dim) (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m) :
    ∀ (e ct' wb' : Nat), ct' < dim → ¬(posB ≤ ct' ∧ ct' < posB + W) →
      QopG dim W posB posS segL segS addrB T e ct' wb'
        = ctlMat dim ct' (wordMap addrB (tableWord posB W T) e wb')
  | 0,     ct', wb', hct, hne => by
      show leafMatG dim W posB posS segL segS ct' (T wb') W = _
      rw [leafMatG_is_ctlMat dim W posB posS segL segS ct' (T wb') hct hpos hne htgt]
      rfl
  | _ + 1, _, _, _, _ => rfl

/-- `segChan_run_gen`'s `hQop`, discharged at an ARBITRARY Nat table. -/
theorem hQopG_holds (dim W posB posS segL segS addrB : Nat) (T : Nat → Nat)
    (hpos : posB + W ≤ dim) (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m)
    (d : Nat) (haddr : ∀ j, j < d → addrB + j < dim) :
    ∀ e ct' wb', e ≤ d → ct' < dim → ¬(posB ≤ ct' ∧ ct' < posB + W) →
      CtlOp dim ct' (QopG dim W posB posS segL segS addrB T e ct' wb')
        (wordMap addrB (tableWord posB W T) e wb') := by
  intro e ct' wb' he hct hne
  rw [QopG_is_ctlMat dim W posB posS segL segS addrB T hpos htgt e ct' wb' hct hne]
  exact CtlOp_ctlMat dim ct' _ hct
    (wordMap_local dim addrB (tableWord posB W T)
      (fun wb => LocalMap_xorBand dim posB W (T wb)) e wb' (fun j hj => haddr j (by omega)))

/-- `segChan_run_gen`'s `hleafXCov`, discharged: a record wire of another sub-block cannot see
    the fold, because the fold only ever touches the position band and its own control. -/
theorem XCov_leafComG (dim W posB posS segL segS : Nat) (hpos : posB + W ≤ dim)
    (htgt : ∀ m, m < W → leafTgt posB posS segL segS m = posB + m)
    (w ct' z : Nat) (hw : w < dim) (hS : ¬(posB ≤ w ∧ w < posB + W)) (hct : ct' < dim)
    (hSc : ¬(posB ≤ ct' ∧ ct' < posB + W)) (hne : w ≠ ct') :
    ∀ n, n ≤ W → XCov dim w (leafComG dim W posB posS segL segS ct' z n) := by
  intro n
  induction n with
  | zero => intro _; exact XCov_skip dim w
  | succ n ih =>
      intro hn
      rw [leafComG_succ]
      refine XCov_useq dim w _ _ (ih (by omega)) ?_
      by_cases hb : Nat.testBit z (W - 1 - n)
      · rw [if_pos hb, htgt (W - 1 - n) (by omega)]
        exact XCov_CNOT dim w ct' (posB + (W - 1 - n)) hw hct (by omega) (by omega) hne (by omega)
      · rw [if_neg hb]; exact XCov_skip dim w

/-! ### §4b THE PACKED LAYOUT — the one the corpus uses, and the one the SPEC side is stated at -/

/-- **THE DEPTH-`d` RUN AT AN ARBITRARY Nat-VALUED TABLE, AT THE PACKED LAYOUT.**
    Every hypothesis of `SegCohNonConst.segChan_run_gen` is discharged here; what is left are the
    two support conditions on the input state, which the `assumes` supplies. -/
theorem segChanG_run_packed (d W sl ss : Nat) (T : Nat → Nat)
    (htgt : ∀ m, m < W → leafTgt (2*d) 1 sl ss m = 2*d + m)
    (v : Matrix (Fin (2 ^ (2*d + W + 2^d))) (Fin 1) ℂ)
    (hanc : ∀ j, j < d → BaseUCom.proj (d + j) (2*d + W + 2^d) false * v = v)
    (hrec : ∀ r ∈ recBand (2*d + W + 1) d,
      BaseUCom.proj r (2*d + W + 2^d) false * v = v) :
    c_eval (segChanG (2*d + W + 2^d) 0 d
        (leafFamT (2*d + W + 2^d) W (2*d) 1 sl ss T) d (2*d + W) (2*d + W + 1) 0) (v * vᴴ)
      = mix (2*d + W + 2^d) (recBand (2*d + W + 1) d)
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            ((QopG (2*d + W + 2^d) W (2*d) 1 sl ss 0 T d (2*d + W) 0 * v)
              * (QopG (2*d + W + 2^d) W (2*d) 1 sl ss 0 T d (2*d + W) 0 * v)ᴴ)) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  refine segChan_run_gen (dim := 2*d + W + 2^d) (addrB := 0) (ancB := d)
    (leaf := leafFamT (2*d + W + 2^d) W (2*d) 1 sl ss T)
    (word := tableWord (2*d) W T)
    (Qop := QopG (2*d + W + 2^d) W (2*d) 1 sl ss 0 T)
    (S := fun w => ¬(2*d ≤ w ∧ w < 2*d + W))
    (fun wb w hw => Blind_tableWord (2*d) W T wb w hw)
    (fun ct' wb' x => leafComG_pure (2*d + W + 2^d) W (2*d) 1 sl ss ct' (T wb') W x)
    (fun w ct' wb' hw hS hct hSc hne =>
      XCov_leafComG (2*d + W + 2^d) W (2*d) 1 sl ss (by omega) htgt w ct' (T wb')
        hw hS hct hSc hne W le_rfl)
    d (2*d + W) (2*d + W + 1) 0 v
    (fun e ct' wb' he _hle hct hSc =>
      hQopG_holds (2*d + W + 2^d) W (2*d) 1 sl ss 0 T (by omega) htgt d
        (fun j hj => by omega) e ct' wb' he hct hSc)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj => by omega) (fun j hj => by omega) ?_ ?_ hrec
  · intro r hr
    have hb := recBand_bounds (2*d + W + 1) d r hr
    omega
  · intro j hj
    have h := hanc j hj
    rwa [show d + j = d + j from rfl] at h

#print axioms QopG_is_ctlMat
#print axioms hQopG_holds
#print axioms XCov_leafComG
#print axioms segChanG_run_packed

/-! ## §5 THE REALISER AT DEPTH `d` MOVES TERM `k` BY **ITS OWN** TABLE ROW

`wordMap` dispatches on the `d` address wires.  §5a reads the address off the basis assignment
without any bit surgery; §5b is the consequence at the `assumes` states. -/

/-- the address the assignment `f` carries on `[addrB, addrB + e)`, in the SAME recursive shape
    `wordMap` dispatches in. -/
def addrVal (addrB : Nat) (f : BasisFn) : Nat → Nat
  | 0     => 0
  | e + 1 => cond (f (addrB + e)) (2 ^ e + addrVal addrB f e) (addrVal addrB f e)

theorem addrVal_zero (addrB : Nat) (f : BasisFn) : addrVal addrB f 0 = 0 := rfl

theorem addrVal_succ (addrB : Nat) (f : BasisFn) (e : Nat) :
    addrVal addrB f (e + 1)
      = cond (f (addrB + e)) (2 ^ e + addrVal addrB f e) (addrVal addrB f e) := rfl

/-- **THE DISPATCH.**  At depth `e` the address-selected write IS the leaf write at the
    word base the address names — at EVERY table, since `word` is a parameter. -/
theorem wordMap_addrVal (addrB : Nat) (word : Nat → BasisFn → BasisFn) :
    ∀ (e wb : Nat) (f : BasisFn), wordMap addrB word e wb f = word (wb + addrVal addrB f e) f
  | 0,     wb, f => by rw [wordMap_zero, addrVal_zero, Nat.add_zero]
  | e + 1, wb, f => by
      rw [wordMap_succ, addrVal_succ]
      cases hc : f (addrB + e)
      · rw [cond_false, cond_false, wordMap_addrVal addrB word e wb f]
      · rw [cond_true, cond_true, wordMap_addrVal addrB word e (wb + 2 ^ e) f]
        rw [show wb + 2 ^ e + addrVal addrB f e = wb + (2 ^ e + addrVal addrB f e) from by omega]

/-- …and the address it reads is the number whose bits the assignment carries. -/
theorem addrVal_of_testBit (addrB : Nat) (f : BasisFn) :
    ∀ (e j : Nat), (∀ i, i < e → f (addrB + i) = Nat.testBit j i) →
      addrVal addrB f e = j % 2 ^ e
  | 0,     j, _  => by rw [addrVal_zero, pow_zero, Nat.mod_one]
  | e + 1, j, hf => by
      rw [addrVal_succ, addrVal_of_testBit addrB f e j (fun i hi => hf i (by omega)),
        hf e (Nat.lt_succ_self e), mod_two_pow_succ j e, bitv_eq j e]
      cases hb : Nat.testBit j e
      · rw [cond_false, if_neg (by simp), Nat.mul_zero, Nat.add_zero]
      · rw [cond_true, if_pos rfl, Nat.mul_one]
        omega

/-! ### §5b THE `assumes` BASIS STATES -/

theorem segBasisAt_addr (d W av pv cv i : Nat) (h : i < d) :
    segBasisAt d W av pv cv i = Nat.testBit av i := by
  unfold segBasisAt
  rw [if_pos h]

theorem segBasisAt_false (d W av pv cv w : Nat) (h1 : ¬ w < d)
    (h2 : ¬(2*d ≤ w ∧ w < 2*d + W)) (h3 : w ≠ 2*d + W) :
    segBasisAt d W av pv cv w = false := by
  unfold segBasisAt
  rw [if_neg h1, if_neg h2, if_neg h3]

/-- **TERM `k` OF THE `assumes` IS MOVED BY `cxFold (T[k])`, NOT BY A FIXED OPERATOR.**
    The depth-`d` realiser, applied to the address-`j` basis state, IS the fold of `CX`s the row
    `T j` names — which is exactly the operator the SPEC side derives from the `ensures`. -/
theorem QopG_term (d W sl ss : Nat) (T : Nat → Nat)
    (htgt : ∀ m, m < W → leafTgt (2*d) 1 sl ss m = 2*d + m)
    (jy ju j : Nat) (hj : j < 2 ^ d) :
    QopG (2*d + W + 2^d) W (2*d) 1 sl ss 0 T d (2*d + W) 0
        * f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju)
      = cxFold (2*d + W + 2^d) (2*d + W) (2*d) (T j) W
          * f_to_vec (2*d + W + 2^d) (segBasisAt d W j jy ju) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hct : 2*d + W < 2*d + W + 2^d := by omega
  have hpos : 2*d + W ≤ 2*d + W + 2^d := by omega
  have hne : ¬(2*d ≤ 2*d + W ∧ 2*d + W < 2*d + W) := by omega
  have hdisp : wordMap 0 (tableWord (2*d) W T) d 0 (segBasisAt d W j jy ju)
      = xorBand (2*d) W (T j) (segBasisAt d W j jy ju) := by
    rw [wordMap_addrVal 0 (tableWord (2*d) W T) d 0 (segBasisAt d W j jy ju),
      addrVal_of_testBit 0 (segBasisAt d W j jy ju) d j
        (fun i hi => by rw [Nat.zero_add]; exact segBasisAt_addr d W j jy ju i hi),
      Nat.mod_eq_of_lt hj, Nat.zero_add]
    rfl
  rw [QopG_is_ctlMat (2*d + W + 2^d) W (2*d) 1 sl ss 0 T hpos htgt d (2*d + W) 0 hct hne,
    ← ctlMat_zero_is_cxFold (2*d + W + 2^d) (2*d + W) (2*d) W (T j) hct hpos hne,
    CtlOp_ctlMat (2*d + W + 2^d) (2*d + W) _ hct
      (wordMap_local (2*d + W + 2^d) 0 (tableWord (2*d) W T)
        (fun wb => LocalMap_xorBand (2*d + W + 2^d) (2*d) W (T wb)) d 0
        (fun i hi => by omega)) (segBasisAt d W j jy ju),
    CtlOp_ctlMat (2*d + W + 2^d) (2*d + W) _ hct
      (LocalMap_xorBand (2*d + W + 2^d) (2*d) W (T j)) (segBasisAt d W j jy ju), hdisp]

/-- **AND SO THE REALISER CARRIES THE WHOLE `assumes` TO THE WHOLE `ensures`** — at a
    symbolic depth, a symbolic word width and an ARBITRARY Nat-valued table. -/
theorem QopG_inVec_is_outVec (d W sl ss : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (htgt : ∀ m, m < W → leafTgt (2*d) 1 sl ss m = 2*d + m)
    (jy ju : Nat) (hju : ju < 2) (g : ℕ → ℂ) :
    QopG (2*d + W + 2^d) W (2*d) 1 sl ss 0 tv d (2*d + W) 0
        * Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre
      = Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet := by
  rw [inVec_nf_generic d W sl ss tf jy ju g, mul_map_sum,
    outVec_is_dataFold_generic d W sl ss tf tv jy ju g htf hW hju]
  refine congrArg List.sum (List.map_congr_left (fun j hj => ?_))
  rw [QopG_term d W sl ss tv htgt jy ju j (List.mem_range.mp hj)]

/-! ## §6 THE ROW BRIDGE AT A SYMBOLIC DEPTH -/

theorem seg_ybound (d W sl ss : Nat) (tf : ℕ → ℂ) :
    toN (SExpr.evalF lkDefs 64 (segCtxG d W sl ss tf) ((SExpr.lit 2).pow (SExpr.var "W")))
      = 2 ^ W := by
  simp only [SExpr.evalF,
    show (segCtxG d W sl ss tf).lookupVar "W" = ((W:Nat):ℂ) from rfl]
  exact toN_pow2 W

theorem seg_ubound (d W sl ss : Nat) (tf : ℕ → ℂ) (jy : Nat) :
    toN (SExpr.evalF lkDefs 64 ((segCtxG d W sl ss tf).withVar "y" ((jy:Nat):ℂ))
      (SExpr.lit 2)) = 2 := by
  simp [SExpr.evalF, toN, toI]

theorem proj_false_mapG (dim w : Nat) (hw : w < dim) (a : Nat → ℂ) (F : Nat → BasisFn) :
    ∀ (l : List Nat), (∀ j ∈ l, F j w = false) →
      BaseUCom.proj w dim false * ((l.map (fun j => a j • f_to_vec dim (F j))).sum)
        = (l.map (fun j => a j • f_to_vec dim (F j))).sum
  | [],     _ => by simp
  | j :: t, h => by
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.mul_smul]
      rw [proj_false_on_f_to_vec dim w hw (F j), h j (by simp),
        proj_false_mapG dim w hw a F t (fun i hi => h i (by simp [hi]))]
      simp

/-- **THE `assumes` STATE IS CLEAN ON THE ANCILLA AND RECORD BANDS** — at a symbolic depth. -/
theorem inVecG_supp (d W sl ss : Nat) (tf : ℕ → ℂ) (jy ju : Nat) (g : ℕ → ℂ)
    (w : Nat) (hw : w < 2*d + W + 2^d) (h1 : ¬ w < d)
    (h2 : ¬(2*d ≤ w ∧ w < 2*d + W)) (h3 : w ≠ 2*d + W) :
    BaseUCom.proj w (2*d + W + 2^d) false
        * Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre
      = Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre := by
  rw [inVec_nf_generic d W sl ss tf jy ju g]
  exact proj_false_mapG (2*d + W + 2^d) w hw _ _ _
    (fun j _ => segBasisAt_false d W j jy ju w h1 h2 h3)

/-- **THE RESIDUAL, AT A SYMBOLIC DEPTH AND AN ARBITRARY TABLE** — the exact `d = 2` shape of
    `SegCohD2.lkSegResidual`, with every numeral replaced by its parameter. -/
noncomputable def lkSegResidualG (d W sl ss : Nat) (tf : ℕ → ℂ)
    (C : BaseCom (2*d + W + 2^d)) : Prop :=
  ∀ jy < 2 ^ W, ∀ ju < 2, ∀ g : ℕ → ℂ,
    c_eval C (Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegPre
        * (Assertion.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
            (2*d + W + 2^d) lkSegPre)ᴴ)
      = branchSum (2*d + W + 2^d) (allMasks (recBand (2*d + W + 1) d))
          (((2 : ℂ) ^ (2 ^ d - 1))⁻¹ •
            (Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g) (2*d + W + 2^d) lkSegKet
              * (Ket.toVec lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
                  (2*d + W + 2^d) lkSegKet)ᴴ))

/-- **…AND IT CLOSES THE ROW** — the generic replacement for
    `SegCohD2.lkSeg_row_at_d2_of_residual`.  The binder bounds are KEPT, exactly as there. -/
theorem lkSeg_row_generic_of_residual (d W sl ss : Nat) (tf : ℕ → ℂ)
    (C : BaseCom (2*d + W + 2^d)) (h : lkSegResidualG d W sl ss tf C) :
    specTriple lkSegReq lkDefs 64 (segCtxG d W sl ss tf) (2*d + W + 2^d) C := by
  intro jy hjy ju hju g
  rw [seg_ybound d W sl ss tf] at hjy
  rw [seg_ubound d W sl ss tf jy] at hju
  have hne : ((2:ℂ) ^ (2 ^ d - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  refine satisfiesKetStab_of_branches lkDefs 64 (segCtxAtG d W sl ss tf jy ju g)
    (2*d + W + 2^d) lkSegKet (allMasks (recBand (2*d + W + 1) d)) _ _ ?_ (h jy hjy ju hju g) ?_
  · rw [lkSeg_restWires_generic d W sl ss tf jy ju g]
    exact allMasks_sub _
  · rw [allMasks_length, recBand_length]
    have hc : ((2 ^ (2 ^ d - 1) : ℕ) : ℂ) = (2:ℂ) ^ (2 ^ d - 1) := by push_cast; ring
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, mul_inv_cancel₀ hne, one_smul]

#print axioms wordMap_addrVal
#print axioms addrVal_of_testBit
#print axioms QopG_term
#print axioms QopG_inVec_is_outVec
#print axioms seg_ybound
#print axioms inVecG_supp
#print axioms lkSeg_row_generic_of_residual

/-! ## §7 THE THREE `Lookup.prog` ROWS, AT A SYMBOLIC DEPTH AND AN ARBITRARY TABLE -/

/-- the table, as an `ArrEnv`. -/
def aenvOf (tv : ℕ → ℕ) : ArrEnv := [("T", tv)]

theorem arrAt_aenvOf (tv : ℕ → ℕ) : arrAt (aenvOf tv) "T" = tv := rfl

/-- **THE `T ≡ 1` TABLE THE `d = 2` POINT USES IS ONE OF THESE** — `rfl`, so the generic
    statement below really does cover the shipped point. -/
theorem aenvOf_one_is_aenvT : aenvOf (fun _ => 1) = aenvT := rfl

/-- the block's own `∀ m < W . posSeg = posAt` conjunct, at the arguments `unaryQROMCoh` passes
    (`segLen = W`, `segStride = 0`) and the packed `posStride = 1`. -/
theorem htgt_packed (d W : Nat) : ∀ m, m < W → leafTgt (2*d) 1 W 0 m = 2*d + m := by
  intro m hm
  show 2*d + 0 * (m / W) + 1 * (m % W) = 2*d + m
  rw [Nat.mod_eq_of_lt hm]
  omega

/-- the twelve parameters at the packed layout: addr `[0,d)`, anc `[d,2d)`, pos `[2d,2d+W)`,
    `posStride = 1`, `segLen = W`, `segStride = 0`, ctl `2d+W`, `base = tOff = 0`,
    records from `2d+W+1`.  `env2` IS `segEnvP [] 2 2` (`rfl` below). -/
def segEnvP (extra : VarEnv) (d W : Nat) : VarEnv :=
  segEnv extra d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1)

theorem env2_is_segEnvP : env2 = segEnvP [] 2 2 := rfl

/-- **THE LOWERING AT THE PACKED LAYOUT.**  No hypothesis: not on `d`, not on `W`, not
    on the table. -/
theorem packed_lowering (extra : VarEnv) (d W : Nat) (tv : ℕ → ℕ) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ ∀ ρ, c_eval C ρ
            = c_eval (segChanG (2*d + W + 2^d) 0 d
                (leafFamT (2*d + W + 2^d) W (2*d) 1 W 0 tv) d (2*d + W) (2*d + W + 1) 0) ρ :=
  segChanG_is_the_lowering_at_generic (aenvOf tv) extra d W 0 d (2*d) 1 W 0
    (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d)

/-- **THE RESIDUAL IS DISCHARGED AT A SYMBOLIC DEPTH AND AN ARBITRARY Nat TABLE.** -/
theorem lkSegResidualG_holds_packed (d W : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64)
    (C : BaseCom (2*d + W + 2^d))
    (hC : ∀ ρ, c_eval C ρ
        = c_eval (segChanG (2*d + W + 2^d) 0 d
            (leafFamT (2*d + W + 2^d) W (2*d) 1 W 0 tv) d (2*d + W) (2*d + W + 1) 0) ρ) :
    lkSegResidualG d W W 0 tf C := by
  intro jy hjy ju hju g
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hanc : ∀ j, j < d → BaseUCom.proj (d + j) (2*d + W + 2^d) false
        * Assertion.toVec lkDefs 64 (segCtxAtG d W W 0 tf jy ju g) (2*d + W + 2^d) lkSegPre
      = Assertion.toVec lkDefs 64 (segCtxAtG d W W 0 tf jy ju g) (2*d + W + 2^d) lkSegPre :=
    fun j hj => inVecG_supp d W W 0 tf jy ju g (d + j) (by omega) (by omega) (by omega) (by omega)
  have hrec : ∀ r ∈ recBand (2*d + W + 1) d,
      BaseUCom.proj r (2*d + W + 2^d) false
          * Assertion.toVec lkDefs 64 (segCtxAtG d W W 0 tf jy ju g) (2*d + W + 2^d) lkSegPre
        = Assertion.toVec lkDefs 64 (segCtxAtG d W W 0 tf jy ju g) (2*d + W + 2^d) lkSegPre := by
    intro r hr
    have hb := recBand_bounds (2*d + W + 1) d r hr
    exact inVecG_supp d W W 0 tf jy ju g r (by omega) (by omega) (by omega) (by omega)
  rw [hC, segChanG_run_packed d W W 0 tv (htgt_packed d W) _ hanc hrec,
    QopG_inVec_is_outVec d W W 0 tf tv htf hW (htgt_packed d W) jy ju hju g]
  rfl

/-! ### §7a THE `unaryQROMSegCoh` ROW -/

/-- **THE SEGMENT ROW, GENERIC IN THE DEPTH AND IN THE TABLE, AT THE PACKED LAYOUT.**

NAMING: NOT `_correct`.  It is generic in `d`, `W` (up to the evaluator's fuel) and in the
Nat-valued table `T`, and its channel is the REAL lowering — but the LAYOUT is pinned (the packed
one, `posStride = 1`, `segLen = W`, `segStride = 0`, `base = tOff = 0`), so it is not generic in
`c : Ctx`.  §7d exhibits the point instances, including a NON-CONSTANT table. -/
theorem unaryQROMSegCoh_row_generic_at_packed_layout (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  obtain ⟨C, hC, hCe⟩ := packed_lowering extra d W tv
  exact ⟨C, hC, lkSeg_row_generic_of_residual d W W 0 tf C
    (lkSegResidualG_holds_packed d W tf tv htf hW C hCe)⟩

/-! ### §7b THE `unaryQROMCoh` ROW — through the `Ctx` congruence -/

theorem unaryQROMCoh_row_generic_at_packed_layout (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  obtain ⟨C, hC, hrow⟩ :=
    unaryQROMSegCoh_row_generic_at_packed_layout extra d W tf tv htf hW
  exact ⟨C, hC,
    FormalRV.Examples.Lookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64
      (2*d + W + 2^d) (segCtxG d W W 0 tf) C
      FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) hrow⟩

/-! ### §7c THE `lookup` ROW -/

theorem segCtxG_ctlW (d W sl ss : Nat) (tf : ℕ → ℂ) :
    toN ((segCtxG d W sl ss tf).lookupVar "ctlW") = 2*d + W := by
  show toN (((2*d + W : Nat) : ℂ)) = 2*d + W
  exact toN_natCast _

theorem segCtxG_tOff (d W sl ss : Nat) (tf : ℕ → ℂ) :
    (segCtxG d W sl ss tf).lookupVar "tOff" = 0 := by
  show ((0 : Nat) : ℂ) = 0
  exact Nat.cast_zero

theorem segCtxG_base (d W sl ss : Nat) (tf : ℕ → ℂ) :
    (segCtxG d W sl ss tf).lookupVar "base" = 0 := by
  show ((0 : Nat) : ℂ) = 0
  exact Nat.cast_zero

/-- **THE `lookup` ROW.**  The channel is `X(ctlW)` in front of the segment lowering —
    exactly `lookup`'s own body (`X(ctlW) ; unaryQROMCoh(…)`), with `unaryQROMCoh`'s body a single
    call to `unaryQROMSegCoh`. -/
theorem lookup_row_generic_at_packed_layout (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d)
            (Com.useq (Com.embedU (BaseUCom.X (2*d + W))) C) := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  obtain ⟨C, hC, hrow⟩ :=
    unaryQROMSegCoh_row_generic_at_packed_layout extra d W tf tv htf hW
  exact ⟨C, hC,
    FormalRV.Examples.Lookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64
      (2*d + W + 2^d) (2*d + W) (segCtxG d W W 0 tf) C
      FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by omega)
      (segCtxG_ctlW d W W 0 tf) (segCtxG_tOff d W W 0 tf) (segCtxG_base d W W 0 tf) hrow⟩

#print axioms packed_lowering
#print axioms lkSegResidualG_holds_packed
#print axioms unaryQROMSegCoh_row_generic_at_packed_layout
#print axioms unaryQROMCoh_row_generic_at_packed_layout
#print axioms lookup_row_generic_at_packed_layout

/-! ## §8 THE LEDGER BINDING

`scripts/surveys/survey_basis_rows.py` only scans Lean files that THEMSELVES bind a `Corpus/` `.prog`.
Without the three `qparmspec_def`s below the rows proved here would be proved and UNCOUNTED; the
three `rfl` pins are what stops them from being about a second, drifting parse. -/

qparmspec_def lkSegReqHere from "FormalRV/Examples/Lookup/Lookup.prog"
  for "unaryQROMSegCoh"
qparmspec_def lkCohReqHere from "FormalRV/Examples/Lookup/Lookup.prog"
  for "unaryQROMCoh"
qparmspec_def lkLookupReqHere from "FormalRV/Examples/Lookup/Lookup.prog" for "lookup"

theorem lkSegReqHere_is_the_corpus_req : lkSegReqHere = lkSegReq := rfl
theorem lkCohReqHere_is_the_corpus_req : lkCohReqHere = lkCohReq := rfl
theorem lkLookupReqHere_is_the_corpus_req : lkLookupReqHere = lkLookupReq := rfl

/-! ## §9 THE CONTROLS

A row generic in `d` and in `T` is worthless if it is secretly still the `T ≡ 1` row, or if its
channel is a lookalike of the lowering.  §9a pins the channel; §9b is the DEMANDED control. -/

/-! ### §9a THE GENERIC ROWS REPROVE THE SHIPPED `d = 2` ONES, AGAINST THE REAL `lkSegC` -/

theorem env1_is_segEnvP : env1 = segEnvP [] 1 2 := rfl

/-- **CONTROL — `SegCohD2Run.unaryQROMSegCoh_row_at_d2`, REPROVED.**  Same statement, same
    `ctx2`, same `dim = 10`, and the SAME channel: `toBaseCom` is a function, so the `C` the
    generic theorem produces at the corpus point IS `SegCohD2.lkSegC`, the `Option.get` of the
    actual `elabAt … |>.toBaseCom`. -/
theorem unaryQROMSegCoh_row_at_d2_via_generic :
    specTriple lkSegReq lkDefs 64 ctx2 10 SegCohD2.lkSegC := by
  obtain ⟨C, hC, hrow⟩ := unaryQROMSegCoh_row_generic_at_packed_layout [] 2 2
    (fun _ => ((1:Nat):ℂ)) (fun _ => 1) (fun _ => rfl) (by norm_num)
  have hCC : C = SegCohD2.lkSegC :=
    Option.some.inj (hC.symm.trans SegCohD2.lkSegC_is_the_lowering)
  rw [← hCC]
  exact hrow

/-- …and the sibling `unaryQROMCoh` row too. -/
theorem unaryQROMCoh_row_at_d2_via_generic :
    specTriple lkCohReq lkDefs 64 ctx2 10 SegCohD2.lkSegC :=
  FormalRV.Examples.Lookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 10 ctx2
    SegCohD2.lkSegC FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num)
    unaryQROMSegCoh_row_at_d2_via_generic

/-! ### §9b THE DEMANDED CONTROL — ALL THREE ROWS AT A **NON-CONSTANT** TABLE -/

/-- `T = [1, 2]` — not constant, and `∀ k < 2^1 . T[k] < 2^2`, so the block's own `requires` is
    satisfiable at it. -/
def tvNC : ℕ → ℕ := fun k => k + 1

noncomputable def tfNC : ℕ → ℂ := fun k => ((k + 1 : Nat) : ℂ)

theorem tfNC_is_tvNC : ∀ k, tfNC k = ((tvNC k : Nat) : ℂ) := fun _ => rfl

theorem tvNC_is_not_constant : ¬ ∃ t0, ∀ j, j < 2 ^ 1 → tvNC j = t0 := by
  rintro ⟨t0, ht⟩
  have h0 : tvNC 0 = t0 := ht 0 (by norm_num)
  have h1 : tvNC 1 = t0 := ht 1 (by norm_num)
  have e0 : tvNC 0 = 1 := rfl
  have e1 : tvNC 1 = 2 := rfl
  omega

theorem tvNC_fits : ∀ k, k < 2 ^ 1 → tvNC k < 2 ^ 2 := by decide

/-- **THE `d = 2` POINT IS DEGENERATE AND THIS ONE IS NOT.**  At `T ≡ 1` the whole data
    action collapses to a single `CNOT (ctlW, posBase)`; at `T = [1,2]` the elaborated circuit is
    a DIFFERENT one — measured on the real parse, at the real `d = 1` env. -/
theorem nonconstant_elaboration_differs :
    cxLits (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7) (segEnvP [] 1 2) lkSegBody)
      ≠ cxLits (elabAt lkGadgets aenvT (6 * 1 + 7) (segEnvP [] 1 2) lkSegBody) := by decide

/-- **ALL THREE ROWS, AT A NON-CONSTANT TABLE, AGAINST THE REAL LOWERING.**
    `d = 1`, `W = 2`, `T = [1, 2]`, `dim = 6`, `ctlW = 4` — the `Lookup.prog` `d = 1` layout.
    This is the witness that the generic rows are not the `T ≡ 1` rows in disguise: at this table
    the data operator is address-DEPENDENT and is NOT any `CNOT`
    (`RealiserGeneric.ctlMat_at_D1_layout_is_not_a_cnot`). -/
theorem all_three_rows_at_a_nonconstant_table :
    ∃ C : BaseCom 6,
      (elabAt lkGadgets (aenvOf tvNC) (6 * 1 + 7) (segEnvP [] 1 2) lkSegBody).toBaseCom
          (aenvOf tvNC) 6 (segEnvP [] 1 2) 0 = some C
        ∧ specTriple lkSegReq lkDefs 64 (segCtxG 1 2 2 0 tfNC) 6 C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxG 1 2 2 0 tfNC) 6 C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxG 1 2 2 0 tfNC) 6
            (Com.useq (Com.embedU (BaseUCom.X 4)) C) := by
  obtain ⟨C, hC, hrow⟩ := unaryQROMSegCoh_row_generic_at_packed_layout [] 1 2 tfNC tvNC
    tfNC_is_tvNC (by norm_num)
  refine ⟨C, hC, hrow, ?_, ?_⟩
  · exact FormalRV.Examples.Lookup.SegToCoh.lkCoh_row_of_lkSeg_row_generic lkDefs 64 6
      (segCtxG 1 2 2 0 tfNC) C
      FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) hrow
  · exact FormalRV.Examples.Lookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64 6 4
      (segCtxG 1 2 2 0 tfNC) C
      FormalRV.Examples.Lookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by norm_num)
      (segCtxG_ctlW 1 2 2 0 tfNC) (segCtxG_tOff 1 2 2 0 tfNC) (segCtxG_base 1 2 2 0 tfNC) hrow

/-! ### §9c THE RECURSION REALLY RUNS AT A NON-CONSTANT TABLE -/

/-- at `d = 3` the ground term the general lowering lowers has `2^3 - 1 = 7` record wires, at a
    NON-CONSTANT table — so the `∃ C` is not satisfied by a degenerate `cskip`. -/
theorem nonconstant_at_d3_really_unrolls :
    (recLits (elabAt lkGadgets (aenvOf tvNC) (6 * 3 + 7) (segEnvP [] 3 2) lkSegBody)).length
        = 2 ^ 3 - 1
      ∧ isGround (elabAt lkGadgets (aenvOf tvNC) (6 * 3 + 7) (segEnvP [] 3 2) lkSegBody)
        = true := ⟨by decide, by decide⟩

/-! ## §10 THE RESIDUAL — WHAT STANDS BETWEEN THESE ROWS AND A `_correct`

Every row above is at ONE context: `segCtxG`, the PACKED layout (`addrBase = 0`, `ancBase = d`,
`posBase = 2d`, `posStride = 1`, `segLen = W`, `segStride = 0`, `ctlW = 2d+W`, `cb = 2d+W+1`,
`base = tOff = 0`, `dim = 2d+W+2^d`).  A `unaryQROMSegCoh_correct` must be generic in `c : Ctx`
too, which is why nothing here carries that stem.

AND ONE PIECE OF THAT GENERALITY IS **FALSE, NOT MISSING**: at `posStride > 1` the `ensures`
leaves unnamed GAPS between the position wires, `restWires` picks them up, and
`SegCohSpecSide.lkSeg_restWires_generic`'s conclusion (`restWires = recBand cb d`) fails.  So a
`_correct` at an arbitrary `posStride` would be FALSE of the obligation as the `.prog` writes it. -/

/-- the same context SHAPE as `segCtxG`, with every base a parameter. -/
noncomputable def segCtxGen (d W addrB ancB posB posS sl ss ct base tOff cb dim : Nat)
    (tf : ℕ → ℂ) : Ctx :=
  { vars := [("d", ((d:Nat):ℂ)), ("W", ((W:Nat):ℂ)), ("addrBase", ((addrB:Nat):ℂ)),
             ("ancBase", ((ancB:Nat):ℂ)), ("posBase", ((posB:Nat):ℂ)),
             ("posStride", ((posS:Nat):ℂ)), ("segLen", ((sl:Nat):ℂ)),
             ("segStride", ((ss:Nat):ℂ)), ("ctlW", ((ct:Nat):ℂ)), ("cb", ((cb:Nat):ℂ)),
             ("base", ((base:Nat):ℂ)), ("tOff", ((tOff:Nat):ℂ)), ("dim", ((dim:Nat):ℂ))],
    arrs := [("T", tf)] }

/-- `segCtxG` IS the packed instance of it — `rfl`, so the residual below is about the same
    object the rows above are about. -/
theorem segCtxGen_is_segCtxG (d W sl ss : Nat) (tf : ℕ → ℂ) :
    segCtxGen d W 0 d (2*d) 1 sl ss (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tf
      = segCtxG d W sl ss tf := rfl

/-- **THE EXACT REMAINING OBLIGATION**, as a self-contained `Prop`: the segment row at a
    SEPARATED but otherwise arbitrary layout, still at `posStride = 1` (see the §10 note on why
    `posStride > 1` is false rather than open).  Nothing below proves it. -/
def lkSeg_row_at_a_general_separated_layout : Prop :=
  ∀ (extra : VarEnv) (d W addrB ancB posB sl ss ct base tOff cb dim : Nat)
    (tv : ℕ → ℕ) (tf : ℕ → ℂ),
    (∀ k, tf k = ((tv k : Nat) : ℂ)) → W + 2 ≤ 64 → 1 ≤ W →
    addrB + d ≤ ancB → ancB + d ≤ posB → posB + W ≤ ct → ct < cb → cb + 2 ^ d ≤ dim + 1 →
    (∀ m, m < W → leafTgt posB 1 sl ss m = posB + m) →
    ∀ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6 * d + 7)
          (segEnv extra d W addrB ancB posB 1 sl ss ct base tOff cb) lkSegBody).toBaseCom
          (aenvOf tv) dim (segEnv extra d W addrB ancB posB 1 sl ss ct base tOff cb) 0 = some C →
      specTriple lkSegReq lkDefs 64
        (segCtxGen d W addrB ancB posB 1 sl ss ct base tOff cb dim tf) dim C

/-- **THE RESIDUAL IS STATED THE RIGHT WAY ROUND** — it IMPLIES the rows proved above, so
    it is a genuine strengthening and not a differently-shaped `Prop` that happens to compile. -/
theorem general_layout_implies_the_packed_rows
    (h : lkSeg_row_at_a_general_separated_layout)
    (extra : VarEnv) (d W : Nat) (tf : ℕ → ℂ) (tv : ℕ → ℕ)
    (htf : ∀ k, tf k = ((tv k : Nat) : ℂ)) (hW : W + 2 ≤ 64) (hW1 : 1 ≤ W)
    (C : BaseCom (2*d + W + 2^d))
    (hC : (elabAt lkGadgets (aenvOf tv) (6 * d + 7) (segEnvP extra d W) lkSegBody).toBaseCom
        (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C) :
    specTriple lkSegReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  exact h extra d W 0 d (2*d) W 0 (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d) tv tf htf hW hW1
    (by omega) (by omega) (by omega) (by omega) (by omega) (htgt_packed d W) C hC

#print axioms lkSegReqHere_is_the_corpus_req
#print axioms lkCohReqHere_is_the_corpus_req
#print axioms lkLookupReqHere_is_the_corpus_req
#print axioms unaryQROMSegCoh_row_at_d2_via_generic
#print axioms unaryQROMCoh_row_at_d2_via_generic
#print axioms tvNC_is_not_constant
#print axioms nonconstant_elaboration_differs
#print axioms all_three_rows_at_a_nonconstant_table
#print axioms nonconstant_at_d3_really_unrolls
#print axioms segCtxGen_is_segCtxG
#print axioms general_layout_implies_the_packed_rows

/-! ## §11 THE CALLER'S OWN ELABORATION — `unaryQROMCoh`'s BODY, AT A SYMBOLIC DEPTH

§7b states the `unaryQROMCoh` row against the SEGMENT lowering, exactly as the shipped
`SegCohD2Run.unaryQROMCoh_row_at_d2` does.  That is only honest if `unaryQROMCoh`'s OWN body
elaborates to the same term — `CohD2.lkCoh_elab_is_lkSeg_elab` proves it at `d = 2` by `rfl`.
Here it is at a SYMBOLIC depth. -/

theorem lkCohBody_elab_gen (aenv : ArrEnv) (extra : VarEnv) (d W : Nat) :
    elabAt lkGadgets aenv (6*d + 8) (segEnvP extra d W)
        FormalRV.Examples.Lookup.CohD2.lkCohBody
      = elabAt lkGadgets aenv (6*d + 7) (segEnvP extra d W)
          (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1)) := rfl

/-- **THE CALLER'S ELABORATE IS THE CALLEE'S, AT EVERY DEPTH** — `unaryQROMCoh` supplies
    `segLen := W`, `segStride := 0` and passes everything else through, so the two terms are EQUAL,
    not merely equivalent.  `CohD2.lkCoh_elab_is_lkSeg_elab` is the `d = 2` instance. -/
theorem lkCoh_elab_is_lkSeg_elab_generic (aenv : ArrEnv) (extra : VarEnv) (d W : Nat) :
    elabAt lkGadgets aenv (6*d + 8) (segEnvP extra d W)
        FormalRV.Examples.Lookup.CohD2.lkCohBody
      = elabAt lkGadgets aenv (6*d + 7) (segEnvP extra d W) lkSegBody :=
  (lkCohBody_elab_gen aenv extra d W).trans
    (lkSegBody_elab_eq_segB extra d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1) aenv).symm

/-- **SO THE `unaryQROMCoh` ROW IS ABOUT `unaryQROMCoh`'s OWN LOWERING.** -/
theorem unaryQROMCoh_row_generic_against_its_own_lowering (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 8) (segEnvP extra d W)
          FormalRV.Examples.Lookup.CohD2.lkCohBody).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (segEnvP extra d W) 0 = some C
        ∧ specTriple lkCohReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  obtain ⟨C, hC, hrow⟩ := unaryQROMCoh_row_generic_at_packed_layout extra d W tf tv htf hW
  exact ⟨C, by rw [lkCoh_elab_is_lkSeg_elab_generic]; exact hC, hrow⟩

#print axioms lkCohBody_elab_gen
#print axioms lkCoh_elab_is_lkSeg_elab_generic
#print axioms unaryQROMCoh_row_generic_against_its_own_lowering

end FormalRV.Examples.Lookup.SegCohAssemble
