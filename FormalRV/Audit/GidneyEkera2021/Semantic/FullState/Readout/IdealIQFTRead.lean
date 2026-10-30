import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.ModExpCall
import FormalRV.QParamSpec.GenvCongr
import FormalRV.Audit.GidneyEkera2021.Semantic.Readout.Fourier.IdealIQFTRead

/-!
# The ideal IQFT read under its full-state row, for any gadget and define table

This module proves, in namespace `CxIQFT`, the full-state row of the IQFT read shared by
`gIdealIQFTRead` (GE2021) and `cxIQFTRead` (CainXu2026), which have the same parameters, body and spec
text. The row takes the gadget table, the define table (`IQRLk`) and the parsed spec as hypotheses, so
each paper instantiates it on its own parse. It defines the read's output column `iqrOut`, proves the
circuit's action on machine words (`iqr_pairAction`) and its lowering (`iqr_lower_gen`), and gives the
row and its action (`iqr_block`, `iqr_rowAction`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The ideal IQFT read under its full-state row, for any gadget and define table

`gIdealIQFTRead` (GE2021) and `cxIQFTRead` (CainXu2026) have the same parameters and body, and
the sources give them the same full-state spec text. The row below takes the gadget table, the define table and the parsed spec as
hypotheses, so each paper instantiates it once. The circuit facts are GE2021's `iqr_lower`,
`c_eval_iqrCom` and `iqr_acts`. The value lemmas generalise GE2021's `ge_rev_value` and
`ge_ladderLen_value` from `geDefs` to any table with the same defines. -/

namespace CxIQFT

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.CorpusShor FormalRV.QParamSpec.QftInv
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets iqrLE iqrHIA iqrHIB iqrHIC iqrLAD geRevBody geLadderBody iqrFloor iqrDepth iqrFloor_le iqrCom iqrMat c_eval_iqrCom iqr_acts iqr_lower IQRParamsAt ge_revBitsN_foldl)
open GEWordContract
open Matrix

/-! ### The defines the row reads -/

def bitD : Defn :=
  { params := ["e", "k"], body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }
def revD : Defn := { params := ["x", "n"], body := geRevBody }
def ladD : Defn := { params := ["wExp", "nA", "m", "i"], body := geLadderBody }
def getD : Defn := { params := ["z", "base", "n"], body := getRegBody }
def setD : Defn := { params := ["z", "base", "n", "v"], body := setRegBody }

/-- a define table carrying the five defines the read row reads, with the shared texts -/
structure IQRLk (de : DefEnv) : Prop where
  bit : de.find? (fun p => p.1 == "bit") = some ("bit", bitD)
  rev : de.find? (fun p => p.1 == "rev") = some ("rev", revD)
  lad : de.find? (fun p => p.1 == "ladderLen") = some ("ladderLen", ladD)
  get : de.find? (fun p => p.1 == "getReg") = some ("getReg", getD)
  set : de.find? (fun p => p.1 == "setReg") = some ("setReg", setD)

theorem rev_value {de : DefEnv} (L : IQRLk de) (F : Nat) (c : Ctx) (Z W : SExpr) (z w : Nat)
    (hZ : SExpr.evalF de (F+1) c Z = (z : ℂ))
    (hW : SExpr.evalF de (F+1) c W = (w : ℂ)) :
    SExpr.evalF de (F+2) c (SExpr.app "rev" [Z, W]) = ((revN w z : Nat) : ℂ) := by
  have hunf : SExpr.evalF de (F+2) c (SExpr.app "rev" [Z, W])
      = SExpr.evalF de (F+1)
          { c with vars := [("x", SExpr.evalF de (F+1) c Z),
                            ("n", SExpr.evalF de (F+1) c W)] ++ c.vars }
          geRevBody := by
    show SExpr.evalF de ((F+1)+1) c (SExpr.app "rev" [Z, W]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [L.rev]
    rfl
  rw [hunf, hZ, hW, geRevBody]
  set c' : Ctx := { c with vars := [("x", ((z : Nat) : ℂ)), ("n", ((w : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hn' : c'.lookupVar "n" = ((w : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hx' : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "x" = ((z : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hn2 : ∀ (zz : ℂ), (c'.withVar "i" zz).lookupVar "n" = ((w : Nat) : ℂ) := by
    intro zz; rw [hc']; simp [Ctx.withVar, Ctx.lookupVar]
  have hi2 : ∀ (k : Nat), (c'.withVar "i" ((k : Nat) : ℂ)).lookupVar "i" = ((k : Nat) : ℂ) := by
    intro k; simp [Ctx.withVar, Ctx.lookupVar]
  rw [valN_sum de (F+1) c' "i" (.var "n") _ w (fun k => bitN z k * 2 ^ (w - 1 - k))
        (valN_var _ _ _ _ _ hn')
        (fun k hk => by
          refine evalF_mul_nat _ _ _ _ _ (bitN z k) (2 ^ (w - 1 - k)) ?_ ?_
          · exact bit_value_gen de L.bit F (c'.withVar "i" ((k : Nat) : ℂ))
              (.var "x") (.var "i") z k (valN_var _ _ _ _ _ (hx' _))
              (valN_var _ _ _ _ _ (hi2 k))
          · refine valN_pow _ _ _ _ _ 2 (w - 1 - k) (evalF_lit_any _ _ _ _) ?_
            refine valN_sub _ _ _ _ _ (w - 1) k ?_ (valN_var _ _ _ _ _ (hi2 k)) (by omega)
            exact valN_sub _ _ _ _ _ w 1 (valN_var _ _ _ _ _ (hn2 _))
              (evalF_lit_any _ _ _ _) (by omega))]
  rw [revN, ge_revBitsN_foldl]

theorem ladderLen_value {de : DefEnv} (L : IQRLk de) (F : Nat) (c : Ctx) (WE NA M : SExpr)
    (wExp nA mv : Nat)
    (hw : SExpr.evalF de (F+1) c WE = ((wExp : Nat) : ℂ))
    (hn : SExpr.evalF de (F+1) c NA = ((nA : Nat) : ℂ))
    (hm : SExpr.evalF de (F+1) c M = ((mv : Nat) : ℂ))
    (hnA : 0 < nA) :
    SExpr.evalF de (F+2) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0])
      = ((iqrDepth wExp mv nA : Nat) : ℂ) := by
  have hunf : SExpr.evalF de (F+2) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0])
      = SExpr.evalF de (F+1)
          { c with vars := [("wExp", SExpr.evalF de (F+1) c WE),
                            ("nA", SExpr.evalF de (F+1) c NA),
                            ("m", SExpr.evalF de (F+1) c M),
                            ("i", SExpr.evalF de (F+1) c (SExpr.lit 0))] ++ c.vars }
          geLadderBody := by
    show SExpr.evalF de ((F+1)+1) c (SExpr.app "ladderLen" [WE, NA, M, SExpr.lit 0]) = _
    conv_lhs => rw [SExpr.evalF]
    rw [L.lad]
    rfl
  rw [hunf, hw, hn, hm, evalF_lit_any, geLadderBody]
  set c' : Ctx := { c with vars := [("wExp", ((wExp : Nat) : ℂ)), ("nA", ((nA : Nat) : ℂ)),
                                    ("m", ((mv : Nat) : ℂ)), ("i", ((0 : Nat) : ℂ))] ++ c.vars }
    with hc'
  have hvw : c'.lookupVar "wExp" = ((wExp : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvn : c'.lookupVar "nA" = ((nA : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvm : c'.lookupVar "m" = ((mv : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hvi : c'.lookupVar "i" = ((0 : Nat) : ℂ) := by rw [hc']; simp [Ctx.lookupVar]
  have hle : iqrFloor wExp mv nA ≤ mv * wExp + 0 := by have := iqrFloor_le wExp mv nA; omega
  rw [valN_sub de (F+1) c' _ _ (mv * wExp + 0) (iqrFloor wExp mv nA)
        (evalF_add_nat _ _ _ _ _ (mv * wExp) 0
          (evalF_mul_nat _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ hvm) (valN_var _ _ _ _ _ hvw))
          (valN_var _ _ _ _ _ hvi))
        (evalF_mul_nat _ _ _ _ _ (mv * wExp / nA) nA
          (valN_fdiv _ _ _ _ _ (mv * wExp) nA
            (evalF_mul_nat _ _ _ _ _ mv wExp (valN_var _ _ _ _ _ hvm) (valN_var _ _ _ _ _ hvw))
            (valN_var _ _ _ _ _ hvn) hnA)
          (valN_var _ _ _ _ _ hvn))
        hle]
  simp only [iqrDepth, iqrFloor, Nat.add_zero]

/-! ### The spec's expressions and their values -/

/-- the read's low band `x`, its window `zc`, the written value, the coefficient, the word -/
def xE : SExpr := .app "getReg" [.var "z", iqrHIA, iqrLAD]
def zcE : SExpr := .app "getReg" [.var "z", iqrHIB, .var "wExp"]
def valE : SExpr := xE.add (((SExpr.lit 2).pow iqrLAD).mul (.var "y"))
def coefE : SExpr :=
  ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt).mul
    (SExpr.omega (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
      ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))
def ampE : SExpr := (SExpr.amp "α" (.var "z")).mul coefE
def outE : SExpr := .app "setReg" [.var "z", iqrHIA, iqrLAD.add (.var "wExp"), valE]
def iqrQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim"))
    (GEFullStatePilot.fullKet2Body "y" (.var "wExp") ampE outE)
def iqrReq : SProp' :=
  (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")).and
    ((SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "wExp")).and
      (SProp'.cmp CmpOp.le iqrHIC (SExpr.var "dim")))

theorem iqp_amp {c : Ctx} {w E m nA : Nat} (h : IQRParamsAt c w E m nA) (a : Nat → ℂ) :
    IQRParamsAt (ampCtx c a) w E m nA := ⟨h.lw, h.le, h.lm, h.ln⟩

theorem iqp_zy {c : Ctx} {w E m nA : Nat} (h : IQRParamsAt c w E m nA) (z y : ℂ) :
    IQRParamsAt ((c.withVar "z" z).withVar "y" y) w E m nA :=
  ⟨lk_ne _ (by decide) (lk_ne _ (by decide) h.lw), lk_ne _ (by decide) (lk_ne _ (by decide) h.le),
    lk_ne _ (by decide) (lk_ne _ (by decide) h.lm), lk_ne _ (by decide) (lk_ne _ (by decide) h.ln)⟩

section Values

variable {de : DefEnv} (L : IQRLk de) {cc : Ctx} {w E m nA : Nat} (h : IQRParamsAt cc w E m nA)
  (hnA : 0 < nA)

include h hnA in
theorem hia_val (Fu : Nat) :
    SExpr.evalF de Fu cc iqrHIA = ((E + iqrFloor w m nA : Nat) : ℂ) := by
  refine evalF_add_nat _ _ _ _ _ E (iqrFloor w m nA) (valN_var _ _ _ _ _ h.le) ?_
  rw [iqrLE, iqrFloor]
  exact evalF_mul_nat _ _ _ _ _ (m * w / nA) nA
    (valN_fdiv _ _ _ _ _ (m * w) nA
      (evalF_mul_nat _ _ _ _ _ m w (valN_var _ _ _ _ _ h.lm) (valN_var _ _ _ _ _ h.lw))
      (valN_var _ _ _ _ _ h.ln) hnA)
    (valN_var _ _ _ _ _ h.ln)

include h in
theorem hib_val (Fu : Nat) : SExpr.evalF de Fu cc iqrHIB = ((E + m * w : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ E (m * w) (valN_var _ _ _ _ _ h.le)
    (evalF_mul_nat _ _ _ _ _ m w (valN_var _ _ _ _ _ h.lm) (valN_var _ _ _ _ _ h.lw))

include h in
theorem hic_val (Fu : Nat) : SExpr.evalF de Fu cc iqrHIC = ((E + (m + 1) * w : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ E ((m + 1) * w) (valN_var _ _ _ _ _ h.le)
    (evalF_mul_nat _ _ _ _ _ (m + 1) w
      (evalF_add_nat _ _ _ _ _ m 1 (valN_var _ _ _ _ _ h.lm) (evalF_lit_any _ _ _ _))
      (valN_var _ _ _ _ _ h.lw))

include L h hnA in
theorem lad_val (F : Nat) :
    SExpr.evalF de (F + 2) cc iqrLAD = ((iqrDepth w m nA : Nat) : ℂ) :=
  ladderLen_value L F cc _ _ _ w nA m (valN_var _ _ _ _ _ h.lw) (valN_var _ _ _ _ _ h.ln)
    (valN_var _ _ _ _ _ h.lm) hnA

variable {z y : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) (hy : cc.lookupVar "y" = (y : ℂ))

include L h hnA hz hy in
theorem val_val (F : Nat) :
    SExpr.evalF de (F + 3) cc valE = ((getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA)
      + 2 ^ iqrDepth w m nA * y : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _
    (getReg_value de L.get (F + 2) cc _ _ _ z _ _ (valN_var _ _ _ _ _ hz) (hia_val h hnA _)
      (lad_val L h hnA F))
    (evalF_mul_nat _ _ _ _ _ _ y
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (lad_val L h hnA (F + 1)))
      (valN_var _ _ _ _ _ hy))

include L h hnA hz hy in
theorem coef_val (F : Nat) :
    SExpr.evalF de (F + 3) cc coefE
      = (Real.sqrt 2 / 2 : ℂ) ^ w
        * ph ((getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y)
            * revN w (getRegN z (E + m * w) w)) (iqrDepth w m nA + w) := by
  have hVAL := val_val L h hnA hz hy F
  have hREV : SExpr.evalF de (F + 3) cc (SExpr.app "rev" [zcE, .var "wExp"])
      = ((revN w (getRegN z (E + m * w) w) : Nat) : ℂ) :=
    rev_value L (F + 1) cc _ _ _ w
      (getReg_value de L.get (F + 1) cc _ _ _ z _ _ (valN_var _ _ _ _ _ hz) (hib_val h _)
        (valN_var _ _ _ _ _ h.lw))
      (valN_var _ _ _ _ _ h.lw)
  have hPW : SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (.var "wExp"))
      = ((2 ^ w : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.lw)
  have hN2 : SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp")))
      = ((2 ^ (iqrDepth w m nA + w) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 (iqrDepth w m nA + w) (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ (iqrDepth w m nA) w (lad_val L h hnA (F + 1))
        (valN_var _ _ _ _ _ h.lw))
  have hA : SExpr.evalF de (F + 3) cc
        ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
      = (Real.sqrt 2 / 2 : ℂ) ^ w := by
    have hre : (((2 ^ w : Nat) : ℂ)).re = (2 : ℝ) ^ w := by
      rw [Complex.natCast_re]; push_cast; ring
    have hsq : SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (.var "wExp")).sqrt
        = ((Real.sqrt ((2 : ℝ) ^ w) : ℝ) : ℂ) := by
      conv_lhs => rw [SExpr.evalF]
      rw [hPW, hre]
    rw [show SExpr.evalF de (F + 3) cc
            ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
          = SExpr.evalF de (F + 3) cc (SExpr.lit 1)
            / SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (.var "wExp")).sqrt from by
        conv_lhs => rw [SExpr.evalF]]
    rw [evalF_lit_any, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
    norm_num
  have hK : SExpr.evalF de (F + 3) cc (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
      = -(((revN w (getRegN z (E + m * w) w)
          * (getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y)
          : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    exact evalF_mul_nat _ _ _ _ _ _ _ hREV hVAL
  have hne : ((2 ^ (iqrDepth w m nA + w) : Nat) : ℂ) ≠ 0 := by
    have hpos : (0 : Nat) < 2 ^ (iqrDepth w m nA + w) := Nat.two_pow_pos _
    exact Nat.cast_ne_zero.mpr (by omega)
  have hB : SExpr.evalF de (F + 3) cc
        (SExpr.omega (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
          ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))
      = ph ((getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y)
          * revN w (getRegN z (E + m * w) w)) (iqrDepth w m nA + w) := by
    rw [show SExpr.evalF de (F + 3) cc
            (SExpr.omega (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
              ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))
          = (if SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))) = 0
             then 1
             else Complex.exp (2 * (Real.pi : ℂ) * Complex.I
                * SExpr.evalF de (F + 3) cc (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
                / SExpr.evalF de (F + 3) cc ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp"))))) from by
        conv_lhs => rw [SExpr.evalF]]
    rw [hN2, hK, if_neg hne, ph]
    congr 1
    push_cast
    ring
  rw [show SExpr.evalF de (F + 3) cc coefE
        = SExpr.evalF de (F + 3) cc ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "wExp")).sqrt)
          * SExpr.evalF de (F + 3) cc
            (SExpr.omega (((SExpr.app "rev" [zcE, .var "wExp"]).mul valE).neg)
              ((SExpr.lit 2).pow (iqrLAD.add (.var "wExp")))) from by
      conv_lhs => rw [coefE, SExpr.evalF]]
  rw [hA, hB]

include L h hnA hz hy in
theorem ampE_val (F : Nat) :
    SExpr.evalF de (F + 4) cc ampE
      = cc.lookupAmp "α" z * ((Real.sqrt 2 / 2 : ℂ) ^ w
        * ph ((getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y)
            * revN w (getRegN z (E + m * w) w)) (iqrDepth w m nA + w)) := by
  have hamp : SExpr.evalF de (F + 4) cc (SExpr.amp "α" (.var "z"))
      = cc.lookupAmp "α" (toN (SExpr.evalF de (F + 4) cc (.var "z"))) := by
    simp only [SExpr.evalF]
  rw [ampE, evalF_mul_any, hamp, valN_toN (valN_var _ _ _ _ _ hz), coef_val L h hnA hz hy (F + 1)]

include L h hnA hz hy in
theorem out_val (F : Nat) :
    SExpr.evalF de (F + 4) cc outE
      = (setRegN z (E + iqrFloor w m nA) (iqrDepth w m nA + w)
          (getRegN z (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y) : ℂ) :=
  setReg_value de L.set (F + 3) cc _ _ _ _ z _ _ _ (valN_var _ _ _ _ _ hz) (hia_val h hnA _)
    (evalF_add_nat _ _ _ _ _ _ w (lad_val L h hnA (F + 1)) (valN_var _ _ _ _ _ h.lw))
    (val_val L h hnA hz hy F)

end Values

/-! ### The circuit's action on machine words -/

/-- the read's output column on the word `u`: `Σ y`, coefficient times the rewritten word -/
noncomputable def iqrOut (dim E m w nA u : Nat) : Vec dim :=
  ∑ y ∈ Finset.range (2 ^ w),
    ((Real.sqrt 2 / 2 : ℂ) ^ w
      * ph ((getRegN u (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y)
          * revN w (getRegN u (E + m * w) w)) (iqrDepth w m nA + w))
      • word dim (setRegN u (E + iqrFloor w m nA) (iqrDepth w m nA + w)
          (getRegN u (E + iqrFloor w m nA) (iqrDepth w m nA) + 2 ^ iqrDepth w m nA * y))

theorem iqr_vec (dim E m w nA u : Nat) (hdim : E + (m + 1) * w ≤ dim) :
    iqrMat dim (E + iqrFloor w m nA) (iqrDepth w m nA) w * word dim u = iqrOut dim E m w nA u := by
  have hle := iqrFloor_le w m nA
  have hbD : E + iqrFloor w m nA + iqrDepth w m nA = E + m * w := by
    simp only [iqrDepth]; omega
  have hmw : (m + 1) * w = m * w + w := by ring
  have hu : word dim u = bketOver (Nat.testBit u) dim (E + iqrFloor w m nA)
      (iqrDepth w m nA + w) (getRegN u (E + iqrFloor w m nA) (iqrDepth w m nA)
        + 2 ^ iqrDepth w m nA * getRegN u (E + iqrFloor w m nA + iqrDepth w m nA) w) := by
    rw [bketOver, GEFullStatePilot.bandOverW_setRegN, ← getRegN_split,
      setRegN_eq_self (Nat.mod_eq_of_lt (getRegN_lt _ _ _)).symm]
    rfl
  rw [hu, iqr_acts dim _ _ _ w _ _ (Nat.testBit u) (by simp only [iqrDepth]; omega)
    (getRegN_lt _ _ _) (getRegN_lt _ _ _) le_rfl, hbD, iqrOut]
  refine Finset.sum_congr rfl (fun y _ ↦ ?_)
  rw [bketOver, GEFullStatePilot.bandOverW_setRegN]
  rfl

/-- the read circuit, on whole machine words -/
theorem iqr_pairAction (dim E m w nA : Nat) (hdim : E + (m + 1) * w ≤ dim) :
    PairAction (iqrCom dim (E + iqrFloor w m nA) (iqrDepth w m nA) w) id (iqrOut dim E m w nA) := by
  intro z z' _ _
  rw [c_eval_iqrCom]
  show iqrMat _ _ _ _ * (word dim z * (word dim z')ᴴ) * (iqrMat _ _ _ _)ᴴ = _
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (iqrMat _ _ _ _)ᴴ, ← Matrix.conjTranspose_mul,
    iqr_vec dim E m w nA z hdim, iqr_vec dim E m w nA z' hdim]

/-! ### The lowering, for any table carrying the read's body -/

/-- GE2021's parsed `gIdealIQFTRead` -/
def geIQRDef : GadgetDef := (GadgetEnv.find geGadgets "gIdealIQFTRead").getD ⟨"", [], .skip, ""⟩

theorem ge_iqr_find : GadgetEnv.find geGadgets "gIdealIQFTRead" = some geIQRDef := rfl

theorem iqr_callNames : CxGenvCongr.callNames geIQRDef.body = [] := rfl

theorem iqr_lower_gen {aenv : ArrEnv} (genv : GadgetEnv) (N : String) (d : GadgetDef)
    (hfind : genv.find N = some d) (hp : d.params = geIQRDef.params)
    (hb : d.body = geIQRDef.body) (hN : isRev N = false)
    (dim wExp expWire mv nA f : Nat) (venv eenv : VarEnv) :
    (elabAt genv aenv (f + 6) eenv
      (Circ.call N [GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA]
        MapExpr.idM)).toBaseCom aenv dim venv 0
    = some (iqrCom dim (expWire + iqrFloor wExp mv nA) (iqrDepth wExp mv nA) wExp) := by
  rw [FormalRV.QParam.elab_call_idM genv aenv (f + 5) eenv hfind _ rfl hN, hp, hb]
  have hX : elabAt genv aenv (f + 5) eenv (geIQRDef.body.substE (geIQRDef.params.zip
      ([GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA].map
        (fun e => GExpr.lit (e.eval eenv aenv)))))
      = elabAt geGadgets aenv (f + 5) eenv (geIQRDef.body.substE (geIQRDef.params.zip
      ([GExpr.lit wExp, GExpr.lit expWire, GExpr.lit mv, GExpr.lit nA].map
        (fun e => GExpr.lit (e.eval eenv aenv))))) := by
    rw [FormalRV.QParam.elabAt_eq_instantiate, FormalRV.QParam.elabAt_eq_instantiate]
    refine CxGenvCongr.instantiate_genv_congr (S := [])
      ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil,
        fun _ h ↦ absurd h List.not_mem_nil⟩ aenv (f + 5) eenv _ ?_
    rw [CxGenvCongr.callNames_substE, iqr_callNames]
    exact fun _ h ↦ absurd h List.not_mem_nil
  rw [hX, ← FormalRV.QParam.elab_call_idM geGadgets aenv (f + 5) eenv ge_iqr_find _
    (m := MapExpr.idM) rfl rfl]
  exact iqr_lower dim wExp expWire mv nA f venv eenv _ _ _ _ MapExpr.idM rfl rfl rfl rfl rfl

/-! ### The row -/

/-- GE2021's `fullKet2_toVec` with a coefficient that depends on the word and the branch -/
theorem fullKet2_toVecF (de : DefEnv) (fuel dim : Nat) (c : Ctx) (v : String) (N A E : SExpr)
    (m : Nat) (s : Nat → Nat → ℂ) (e : Nat → Nat → Nat) (hvd : v ≠ "dim")
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hN : ∀ z : Nat, SExpr.evalF de fuel (c.withVar "z" (z : ℂ)) N = (m : ℂ))
    (hA : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) A =
      c.lookupAmp "α" z * s z j)
    (hE : ∀ z j : Nat, SExpr.evalF de fuel ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)) E =
      (e z j : ℂ)) :
    Ket.toVec de fuel c dim
        (.sum "z" ((SExpr.lit 2).pow (.var "dim")) (GEFullStatePilot.fullKet2Body v N A E)) =
      ∑ z ∈ Finset.range (2 ^ dim),
        c.lookupAmp "α" z • ∑ j ∈ Finset.range (2 ^ m), s z j • word dim (e z j) := by
  rw [FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ dim)
    (valN_pow _ _ _ _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hd))]
  apply Finset.sum_congr rfl
  intro z _
  rw [GEFullStatePilot.fullKet2Body, FormalRV.QParamSpec.Hoare.FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ (2 ^ m)
      (valN_pow _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _) (hN z)), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [toVec_smul, hA z j, smul_smul, toVec_of_isBasis de fuel _ dim _ rfl]
  congr 1
  apply f_to_vec_congr
  intro q hq
  have hd' : ((c.withVar "z" (z : ℂ)).withVar v (j : ℂ)).lookupVar "dim" = (dim : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ hvd, lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hd
  rw [FormalRV.Audit.GidneyEkera2021.HoareLookupAddWriters.rangeValue_at de fuel _ E
    (.lit 0) (.var "dim") (e z j) 0 dim q _ (hE z j) (evalF_lit_any _ _ _ _)
    (valN_var _ _ _ _ _ hd'), if_pos (by omega), Nat.sub_zero]

theorem iqr_req {de : DefEnv} {fu : Nat} {c : Ctx} {dim w E m nA : Nat}
    (h : IQRParamsAt c w E m nA) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hr : SProp'.holds de fu c iqrReq) : 0 < nA ∧ 0 < w ∧ E + (m + 1) * w ≤ dim := by
  obtain ⟨h1, h2, h3⟩ := hr
  exact ⟨lt_of_holds _ _ _ _ _ 0 nA (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.ln) h1,
    lt_of_holds _ _ _ _ _ 0 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.lw) h2,
    le_of_holds _ _ _ _ _ _ _ (hic_val h _) (valN_var _ _ _ _ _ hd) h3⟩

section Row

variable {de : DefEnv} (L : IQRLk de) (b : SpecBlock) (hbind : b.binders = [("α", none)])
  (hA : b.assumes = some { ket := fullKet (.var "z") }) (hE : b.ensures = some { ket := iqrQk })
  (hR : b.requires = iqrReq)

include L hA hE hbind hR in
theorem iqr_block (F dim w E m nA : Nat) (c : Ctx) (h : IQRParamsAt c w E m nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) :
    Block b de (F + 4) c dim (iqrCom dim (E + iqrFloor w m nA) (iqrDepth w m nA) w) := by
  refine block_of_pairActionR b de (F + 4) dim c _ (.var "z")
    (GEFullStatePilot.fullKet2Body "y" (.var "wExp") ampE outE) id (iqrOut dim E m w nA)
    hbind hA hE hd ?_ ?_ ?_ ?_
  · intro a _ z
    exact valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)
  · intro a hr
    rw [hR] at hr
    obtain ⟨hnA, _, _⟩ := iqr_req (iqp_amp h a) hd hr
    have hp := fun (z y : Nat) ↦ iqp_zy (iqp_amp h a) (z : ℂ) (y : ℂ)
    rw [fullKet2_toVecF de (F + 4) dim (ampCtx c a) "y" (.var "wExp") ampE outE w _ _ (by decide)
      hd (fun z ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) h.lw))
      (fun z y ↦ ampE_val L (hp z y) hnA (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) (lookupVar_withVar_shadows _ _ _) F)
      (fun z y ↦ out_val L (hp z y) hnA (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) (lookupVar_withVar_shadows _ _ _) F)]
    exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)
  · intro a _
    exact GEFullStatePilot.fullKet2_wires de (F + 4) dim _ "y" _ _ _ w (by decide) hd
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) h.lw))
  · intro a hr
    rw [hR] at hr
    exact iqr_pairAction dim E m w nA (iqr_req (iqp_amp h a) hd hr).2.2

include L hA hE hbind hR in
/-- the read row's action, read from the row alone -/
theorem iqr_rowAction (F dim w E m nA : Nat) (c : Ctx) (h : IQRParamsAt c w E m nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hnA : 0 < nA) (hw : 0 < w)
    (hdim : E + (m + 1) * w ≤ dim) (C : BaseCom dim) (hrow : Block b de (F + 4) c dim C) :
    PairAction C id (iqrOut dim E m w nA) := by
  have hreq : ∀ a, SProp'.holds de (F + 4) (ampCtx c a) b.requires := fun a ↦ by
    rw [hR]
    exact ⟨holds_lt _ _ _ _ _ 0 nA (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.ln) hnA,
      holds_lt _ _ _ _ _ 0 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.lw) hw,
      holds_le _ _ _ _ _ _ _ (hic_val (iqp_amp h a) _) (valN_var _ _ _ _ _ hd) hdim⟩
  refine pairAction_of_blockR b de (F + 4) dim c C (.var "z")
    (GEFullStatePilot.fullKet2Body "y" (.var "wExp") ampE outE) id (iqrOut dim E m w nA)
    hbind hA hE hd (fun a _ z ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)) ?_ ?_ hreq hrow
  · intro a hr
    have hp := fun (z y : Nat) ↦ iqp_zy (iqp_amp h a) (z : ℂ) (y : ℂ)
    rw [fullKet2_toVecF de (F + 4) dim (ampCtx c a) "y" (.var "wExp") ampE outE w _ _ (by decide)
      hd (fun z ↦ valN_var _ _ _ _ _ (lk_ne _ (by decide) h.lw))
      (fun z y ↦ ampE_val L (hp z y) hnA (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) (lookupVar_withVar_shadows _ _ _) F)
      (fun z y ↦ out_val L (hp z y) hnA (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) (lookupVar_withVar_shadows _ _ _) F)]
    exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)
  · intro a _
    exact GEFullStatePilot.fullKet2_wires de (F + 4) dim _ "y" _ _ _ w (by decide) hd
      (valN_var _ _ _ _ _ (lk_ne _ (by decide) h.lw))

end Row

#verify_clean iqr_pairAction
#verify_clean iqr_lower_gen
#verify_clean iqr_block
#verify_clean iqr_rowAction

end CxIQFT
