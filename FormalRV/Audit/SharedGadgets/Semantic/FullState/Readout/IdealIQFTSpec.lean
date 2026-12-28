import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTFold
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTRead
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.ChainIdealIQFT

/-!
# The ideal IQFT's full-state row, for any define table

This module states, in namespace `IQFT`, the full-state row of the ideal inverse QFT whose spec
text is shared by GE2021's `gIdealIQFT` and CainXu2026's `cxIQFT`. Only the `requires` differ,
CainXu2026's carrying extra layout conjuncts; `iqft_decode` and `iqft_encode` read and produce the
six conjuncts both share, and `iqft_fold_of_facts` derives the fold's side conditions from them. The
row for any table and spec carrying the shared text is `iqft_block`, with its pair action
`iqft_rowAct`.
-/

set_option autoImplicit false

/-! ## The ideal IQFT's full-state row, for any define table

The spec text is the one agreed with GE2021 for `gIdealIQFT` and `cxIQFT`. Only the requires
differ: CainXu's carries extra layout conjuncts. `iqft_decode` reads the six conjuncts both
share. -/

namespace FormalRV.Audit.SharedGadgets.IQFT

open FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QftInv
open FormalRV.Audit.SharedGadgets.SemanticProof (giqft_toI_sub)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The spec's expressions -/

def MwE : SExpr := (SExpr.var "numMults").mul (.var "wExp")
def nBE : SExpr := MwE.sub (.var "nA")
def aRevE : SExpr := .app "rev" [.app "getReg" [.var "z", .var "expWire", .var "nA"], .var "nA"]
def bRevE : SExpr :=
  .app "rev" [.app "getReg" [.var "z", (SExpr.var "expWire").add (.var "nA"), nBE], nBE]
def vLoE : SExpr := (SExpr.var "v").mod ((SExpr.lit 2).pow (.var "nA"))
def vHiE : SExpr := (SExpr.var "v").fdiv ((SExpr.lit 2).pow (.var "nA"))
def fcoefE : SExpr :=
  ((SExpr.lit 1).div ((SExpr.lit 2).pow MwE).sqrt).mul
    ((SExpr.omega ((aRevE.mul vLoE).neg) ((SExpr.lit 2).pow (.var "nA"))).mul
      (SExpr.omega ((bRevE.mul vHiE).neg) ((SExpr.lit 2).pow nBE)))
def fampE : SExpr := (SExpr.amp "α" (.var "z")).mul fcoefE
def foutE : SExpr := .app "setReg" [.var "z", .var "expWire", MwE, .var "v"]
def iqftQk : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (FullState.fullKet2Body "v" MwE fampE foutE)

structure IQFTPar (cc : Ctx) (w E M nA : Nat) : Prop where
  lw : cc.lookupVar "wExp" = (w : ℂ)
  le : cc.lookupVar "expWire" = (E : ℂ)
  lM : cc.lookupVar "numMults" = (M : ℂ)
  ln : cc.lookupVar "nA" = (nA : ℂ)

theorem iqfp_amp {c : Ctx} {w E M nA : Nat} (h : IQFTPar c w E M nA) (a : Nat → ℂ) :
    IQFTPar (ampCtx c a) w E M nA := ⟨h.lw, h.le, h.lM, h.ln⟩

theorem iqfp_zv {c : Ctx} {w E M nA : Nat} (h : IQFTPar c w E M nA) (z v : ℂ) :
    IQFTPar ((c.withVar "z" z).withVar "v" v) w E M nA :=
  ⟨lk_ne _ (by decide) (lk_ne _ (by decide) h.lw), lk_ne _ (by decide) (lk_ne _ (by decide) h.le),
    lk_ne _ (by decide) (lk_ne _ (by decide) h.lM), lk_ne _ (by decide) (lk_ne _ (by decide) h.ln)⟩

/-! ### Two evaluation shapes the spec uses -/

theorem omega_val {de : DefEnv} {fu : Nat} {cc : Ctx} (X Y N : SExpr) (x y n : Nat)
    (hX : SExpr.evalF de fu cc X = (x : ℂ)) (hY : SExpr.evalF de fu cc Y = (y : ℂ))
    (hN : SExpr.evalF de fu cc N = ((2 ^ n : Nat) : ℂ)) :
    SExpr.evalF de fu cc (SExpr.omega ((X.mul Y).neg) N) = ph (y * x) n := by
  have hK : SExpr.evalF de fu cc ((X.mul Y).neg) = -(((x * y : Nat) : ℂ)) := by
    conv_lhs => rw [SExpr.evalF]
    congr 1
    exact evalF_mul_nat _ _ _ _ _ _ _ hX hY
  have hne : ((2 ^ n : Nat) : ℂ) ≠ 0 := by
    have hpos : (0 : Nat) < 2 ^ n := Nat.two_pow_pos _
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [show SExpr.evalF de fu cc (SExpr.omega ((X.mul Y).neg) N)
        = (if SExpr.evalF de fu cc N = 0 then 1
           else Complex.exp (2 * (Real.pi : ℂ) * Complex.I
              * SExpr.evalF de fu cc ((X.mul Y).neg) / SExpr.evalF de fu cc N)) from by
      conv_lhs => rw [SExpr.evalF]]
  rw [hN, hK, ite_eq_right hne, ph]
  congr 1
  push_cast
  ring

theorem invSqrt_val {de : DefEnv} {fu : Nat} {cc : Ctx} (P : SExpr) (p : Nat)
    (hP : SExpr.evalF de fu cc P = ((2 ^ p : Nat) : ℂ)) :
    SExpr.evalF de fu cc ((SExpr.lit 1).div P.sqrt) = (Real.sqrt 2 / 2 : ℂ) ^ p := by
  have hre : (((2 ^ p : Nat) : ℂ)).re = (2 : ℝ) ^ p := by
    rw [Complex.natCast_re]; push_cast; ring
  have hsq : SExpr.evalF de fu cc P.sqrt = ((Real.sqrt ((2 : ℝ) ^ p) : ℝ) : ℂ) := by
    conv_lhs => rw [SExpr.evalF]
    rw [hP, hre]
  rw [show SExpr.evalF de fu cc ((SExpr.lit 1).div P.sqrt)
        = SExpr.evalF de fu cc (SExpr.lit 1) / SExpr.evalF de fu cc P.sqrt from by
      conv_lhs => rw [SExpr.evalF]]
  rw [evalF_lit_any, hsq, FormalRV.QParam.Ex1.sqrt2_half_pow]
  norm_num

/-! ### The column's values -/

section Values

variable {de : DefEnv} (L : IQRLk de) {cc : Ctx} {w E M nA : Nat} (h : IQFTPar cc w E M nA)
  {z v : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) (hv : cc.lookupVar "v" = (v : ℂ))

include h in
theorem mw_val (fu : Nat) : SExpr.evalF de fu cc MwE = ((M * w : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.lM) (valN_var _ _ _ _ _ h.lw)

include h in
theorem nb_val (fu : Nat) (hle : nA ≤ M * w) :
    SExpr.evalF de fu cc nBE = ((M * w - nA : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ (mw_val h fu) (valN_var _ _ _ _ _ h.ln) hle

include L h hz hv in
theorem fcoef_val (F : Nat) (hle : nA ≤ M * w) :
    SExpr.evalF de (F + 3) cc fcoefE
      = (Real.sqrt 2 / 2 : ℂ) ^ (M * w)
        * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
          * ph (v / 2 ^ nA * revN (M * w - nA) (getRegN z (E + nA) (M * w - nA)))
            (M * w - nA)) := by
  have hp : ∀ fu, SExpr.evalF de fu cc ((SExpr.lit 2).pow (.var "nA")) = ((2 ^ nA : Nat) : ℂ) :=
    fun fu ↦ valN_pow _ _ _ _ _ 2 nA (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.ln)
  have hA : SExpr.evalF de (F + 3) cc aRevE = ((revN nA (getRegN z E nA) : Nat) : ℂ) :=
    rev_value L (F + 1) cc _ _ _ nA
    (getReg_value de L.get (F + 1) cc _ _ _ z E nA (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.le) (valN_var _ _ _ _ _ h.ln)) (valN_var _ _ _ _ _ h.ln)
  have hB : SExpr.evalF de (F + 3) cc bRevE
      = ((revN (M * w - nA) (getRegN z (E + nA) (M * w - nA)) : Nat) : ℂ) :=
    rev_value L (F + 1) cc _ _ _ (M * w - nA)
    (getReg_value de L.get (F + 1) cc _ _ _ z (E + nA) (M * w - nA) (valN_var _ _ _ _ _ hz)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.le) (valN_var _ _ _ _ _ h.ln))
      (nb_val h _ hle)) (nb_val h _ hle)
  rw [fcoefE, evalF_mul_any, evalF_mul_any,
    invSqrt_val _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (mw_val h _)),
    omega_val aRevE vLoE _ _ _ nA hA (valN_mod _ _ _ _ _ v _ (valN_var _ _ _ _ _ hv) (hp _)
      (Nat.two_pow_pos _)) (hp _),
    omega_val bRevE vHiE _ _ _ (M * w - nA) hB
      (valN_fdiv _ _ _ _ _ v _ (valN_var _ _ _ _ _ hv) (hp _) (Nat.two_pow_pos _))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (nb_val h _ hle))]

include L h hz hv in
theorem famp_val (F : Nat) (hle : nA ≤ M * w) :
    SExpr.evalF de (F + 3) cc fampE
      = cc.lookupAmp "α" z * ((Real.sqrt 2 / 2 : ℂ) ^ (M * w)
        * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
          * ph (v / 2 ^ nA * revN (M * w - nA) (getRegN z (E + nA) (M * w - nA)))
            (M * w - nA))) := by
  have hamp : SExpr.evalF de (F + 3) cc (SExpr.amp "α" (.var "z"))
      = cc.lookupAmp "α" (toN (SExpr.evalF de (F + 3) cc (.var "z"))) := by
    simp only [SExpr.evalF]
  rw [fampE, evalF_mul_any, hamp, valN_toN (valN_var _ _ _ _ _ hz), fcoef_val L h hz hv F hle]

include L h hz hv in
theorem fout_val (F : Nat) :
    SExpr.evalF de (F + 3) cc foutE = (setRegN z E (M * w) v : ℂ) :=
  setReg_value de L.set (F + 2) cc _ _ _ _ z E (M * w) v (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ h.le) (mw_val h _) (valN_var _ _ _ _ _ hv)

end Values

/-! ### The requires both papers share -/

/-- the values the shared requires compare -/
theorem iqft_evals {de : DefEnv} {fu : Nat} {cc : Ctx} {w E M nA dim : Nat}
    (h : IQFTPar cc w E M nA) (hd : cc.lookupVar "dim" = (dim : ℂ)) :
    toI (SExpr.evalF de fu cc (SExpr.lit 0)) = (0 : ℤ) ∧
      toI (SExpr.evalF de fu cc (SExpr.var "nA")) = (nA : ℤ) ∧
      toI (SExpr.evalF de fu cc (SExpr.var "wExp")) = (w : ℤ) ∧
      toI (SExpr.evalF de fu cc (SExpr.var "dim")) = (dim : ℤ) ∧
      toI (SExpr.evalF de fu cc ((SExpr.var "expWire").add MwE)) = ((E + M * w : Nat) : ℤ) ∧
      toI (SExpr.evalF de fu cc nBE) = (M * w : ℤ) - (nA : ℤ) := by
  have e0 : toI (SExpr.evalF de fu cc (SExpr.lit 0)) = (0 : ℤ) := by
    rw [evalF_lit_any]; exact toI_natCast 0
  have enA : toI (SExpr.evalF de fu cc (SExpr.var "nA")) = (nA : ℤ) := by
    rw [valN_var _ _ _ _ _ h.ln]; exact toI_natCast nA
  have ewE : toI (SExpr.evalF de fu cc (SExpr.var "wExp")) = (w : ℤ) := by
    rw [valN_var _ _ _ _ _ h.lw]; exact toI_natCast w
  have edim : toI (SExpr.evalF de fu cc (SExpr.var "dim")) = (dim : ℤ) := by
    rw [valN_var _ _ _ _ _ hd]; exact toI_natCast dim
  have eHI : toI (SExpr.evalF de fu cc ((SExpr.var "expWire").add MwE))
      = ((E + M * w : Nat) : ℤ) := by
    rw [evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.le) (mw_val h _)]; exact toI_natCast _
  have eNB : toI (SExpr.evalF de fu cc nBE) = (M * w : ℤ) - (nA : ℤ) := by
    have hsub : SExpr.evalF de fu cc nBE
        = SExpr.evalF de fu cc MwE - SExpr.evalF de fu cc (SExpr.var "nA") := by
      conv_lhs => rw [nBE, SExpr.evalF]
    rw [hsub, mw_val h fu, valN_var _ _ _ _ _ h.ln, giqft_toI_sub]
    push_cast
    ring
  exact ⟨e0, enA, ewE, edim, eHI, eNB⟩

theorem iqft_mod_eval {de : DefEnv} {fu : Nat} {cc : Ctx} {w E M nA : Nat}
    (h : IQFTPar cc w E M nA) (hw : 0 < w) :
    toI (SExpr.evalF de fu cc ((SExpr.var "nA").mod (SExpr.var "wExp")))
      = ((nA % w : Nat) : ℤ) := by
  rw [valN_mod _ _ _ _ _ nA w (valN_var _ _ _ _ _ h.ln) (valN_var _ _ _ _ _ h.lw) hw]
  exact toI_natCast _

theorem iqft_decode {de : DefEnv} {fu : Nat} {cc : Ctx} {w E M nA dim : Nat}
    (h : IQFTPar cc w E M nA) (hd : cc.lookupVar "dim" = (dim : ℂ))
    (c1 : SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")))
    (c2 : SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "wExp")))
    (c3 : SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) nBE))
    (c4 : SProp'.holds de fu cc
      (SProp'.cmp CmpOp.eq ((SExpr.var "nA").mod (SExpr.var "wExp")) (SExpr.lit 0)))
    (c5 : SProp'.holds de fu cc (SProp'.cmp CmpOp.le nBE (SExpr.var "nA")))
    (c6 : SProp'.holds de fu cc
      (SProp'.cmp CmpOp.le ((SExpr.var "expWire").add MwE) (SExpr.var "dim"))) :
    0 < w ∧ nA % w = 0 ∧ nA < M * w ∧ M * w - nA ≤ nA ∧ E + M * w ≤ dim := by
  obtain ⟨e0, enA, ewE, edim, eHI, eNB⟩ := iqft_evals (de := de) (fu := fu) h hd
  have hwE : 0 < w := by
    have hx : (0 : ℤ) < (w : ℤ) := by rw [← e0, ← ewE]; exact c2
    omega
  have hlt : nA < M * w := by
    have hx : (0 : ℤ) < (M * w : ℤ) - (nA : ℤ) := by rw [← e0, ← eNB]; exact c3
    omega
  have hmod : nA % w = 0 := by
    have hm := iqft_mod_eval (de := de) (fu := fu) h hwE
    have hx : ((nA % w : Nat) : ℤ) = (0 : ℤ) := by rw [← e0, ← hm]; exact c4
    omega
  have hhi : M * w - nA ≤ nA := by
    have hx : (M * w : ℤ) - (nA : ℤ) ≤ (nA : ℤ) := by rw [← eNB, ← enA]; exact c5
    omega
  have hdimN : E + M * w ≤ dim := by
    have hx : ((E + M * w : Nat) : ℤ) ≤ (dim : ℤ) := by rw [← edim, ← eHI]; exact c6
    omega
  exact ⟨hwE, hmod, hlt, hhi, hdimN⟩

/-- the six shared conjuncts, from the layout facts: `iqft_decode`'s converse -/
theorem iqft_encode {de : DefEnv} {fu : Nat} {cc : Ctx} {w E M nA dim : Nat}
    (h : IQFTPar cc w E M nA) (hd : cc.lookupVar "dim" = (dim : ℂ)) (hw : 0 < w)
    (hmod : nA % w = 0) (hlt : nA < M * w) (hhi : M * w - nA ≤ nA) (hfit : E + M * w ≤ dim) :
    SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")) ∧
      SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "wExp")) ∧
      SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) nBE) ∧
      SProp'.holds de fu cc
        (SProp'.cmp CmpOp.eq ((SExpr.var "nA").mod (SExpr.var "wExp")) (SExpr.lit 0)) ∧
      SProp'.holds de fu cc (SProp'.cmp CmpOp.le nBE (SExpr.var "nA")) ∧
      SProp'.holds de fu cc
        (SProp'.cmp CmpOp.le ((SExpr.var "expWire").add MwE) (SExpr.var "dim")) := by
  obtain ⟨e0, enA, ewE, edim, eHI, eNB⟩ := iqft_evals (de := de) (fu := fu) h hd
  have hm := iqft_mod_eval (de := de) (fu := fu) h hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show toI _ < toI _
    rw [e0, enA]; omega
  · show toI _ < toI _
    rw [e0, ewE]; omega
  · show toI _ < toI _
    rw [e0, eNB]; omega
  · show toI _ = toI _
    rw [hm, e0]; simp [hmod]
  · show toI _ ≤ toI _
    rw [eNB, enA]; omega
  · show toI _ ≤ toI _
    rw [eHI, edim]; push_cast; omega

/-- the fold's side conditions, from the shared requires -/
theorem iqft_fold_of_facts {dim E w nA M : Nat} (C : Nat → BaseCom dim) (hw : 0 < w)
    (hmod : nA % w = 0) (hlt : nA < M * w) (hhi : M * w - nA ≤ nA) (hfit : E + M * w ≤ dim)
    (hC : ∀ m, m < M → PairAction (C m) id (iqrOut dim E m w nA)) :
    PairAction ((List.range M).foldl (fun acc m ↦ Com.useq acc (C m)) Com.cskip) id
      (iqftState dim E w nA M) := by
  obtain ⟨K, rfl⟩ : ∃ K, nA = K * w :=
    ⟨nA / w, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
  have hKM : K ≤ M := by
    by_contra hK
    have : M * w ≤ K * w := Nat.mul_le_mul_right w (by omega)
    omega
  exact iqft_fold C hw hKM (by rw [Nat.sub_mul]; exact hhi) hfit hC

/-! ### The row, for any table and spec carrying the shared text -/

section Row

variable {de : DefEnv} (L : IQRLk de) (b : SpecBlock) (hbind : b.binders = [("α", none)])
  (hA : b.assumes = some { ket := fullKet (.var "z") }) (hE : b.ensures = some { ket := iqftQk })

include L in
/-- the column's vector, at any amplitudes -/
theorem iqft_colQ (F dim w E M nA : Nat) (c : Ctx) (h : IQFTPar c w E M nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlt : nA < M * w) (a : Nat → ℂ) :
    Ket.toVec de (F + 3) (ampCtx c a) dim (.sum "z" ((SExpr.lit 2).pow (.var "dim"))
      (FormalRV.Audit.SharedGadgets.FullState.fullKet2Body "v" MwE fampE foutE)) =
      outKet dim (iqftState dim E w nA M) a := by
  have hp := fun (z v : Nat) ↦ iqfp_zv (iqfp_amp h a) (z : ℂ) (v : ℂ)
  rw [fullKet2_toVecF de (F + 3) dim (ampCtx c a) "v" MwE fampE foutE (M * w) _ _ (by decide)
    hd (fun z ↦ mw_val (iqfp_amp (c := c.withVar "z" (z : ℂ)) ⟨lk_ne _ (by decide) h.lw,
        lk_ne _ (by decide) h.le, lk_ne _ (by decide) h.lM, lk_ne _ (by decide) h.ln⟩ a) _)
    (fun z v ↦ famp_val L (hp z v) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
      (lookupVar_withVar_shadows _ _ _) F (by omega))
    (fun z v ↦ fout_val L (hp z v) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
      (lookupVar_withVar_shadows _ _ _) F)]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)

/-- the column's wires cover the machine -/
theorem iqft_colW {de : DefEnv} (F dim w E M nA : Nat) (c : Ctx) (h : IQFTPar c w E M nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (a : Nat → ℂ) :
    restWires dim (Ket.wires de (F + 3) (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim"))
      (FormalRV.Audit.SharedGadgets.FullState.fullKet2Body "v" MwE fampE foutE))) = [] :=
  FullState.fullKet2_wires de (F + 3) dim _ "v" _ _ _ (M * w) (by decide) hd
    (mw_val (cc := ((ampCtx c a).withVar "z" (0 : ℂ))) ⟨lk_ne _ (by decide) h.lw,
      lk_ne _ (by decide) h.le, lk_ne _ (by decide) h.lM, lk_ne _ (by decide) h.ln⟩ _)

include L hA hE hbind in
theorem iqft_block (F dim w E M nA : Nat) (c : Ctx) (h : IQFTPar c w E M nA)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hfacts : ∀ a, SProp'.holds de (F + 3) (ampCtx c a) b.requires →
      0 < w ∧ nA % w = 0 ∧ nA < M * w ∧ M * w - nA ≤ nA ∧ E + M * w ≤ dim)
    (C : BaseCom dim)
    (hact : 0 < w → nA % w = 0 → nA < M * w → M * w - nA ≤ nA → E + M * w ≤ dim →
      PairAction C id (iqftState dim E w nA M)) :
    Block b de (F + 3) c dim C := by
  refine block_of_pairActionR b de (F + 3) dim c C (.var "z")
    (FullState.fullKet2Body "v" MwE fampE foutE) id (iqftState dim E w nA M)
    hbind hA hE hd ?_ ?_ ?_ ?_
  · intro a _ z
    exact valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)
  · intro a hr
    obtain ⟨_, _, hlt, _, _⟩ := hfacts a hr
    exact iqft_colQ L F dim w E M nA c h hd hlt a
  · intro a _
    exact iqft_colW F dim w E M nA c h hd a
  · intro a hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfacts a hr
    exact hact h1 h2 h3 h4 h5

include L hA hE hbind in
/-- the row's pair action, read from the row alone -/
theorem iqft_rowAct (F dim w E M nA : Nat) (c : Ctx) (h : IQFTPar c w E M nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlt : nA < M * w)
    (hreq : ∀ a, SProp'.holds de (F + 3) (ampCtx c a) b.requires)
    (C : BaseCom dim) (hrow : Block b de (F + 3) c dim C) :
    PairAction C id (iqftState dim E w nA M) :=
  pairAction_of_blockR b de (F + 3) dim c C (.var "z")
    (FullState.fullKet2Body "v" MwE fampE foutE) id (iqftState dim E w nA M)
    hbind hA hE hd (fun _ _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
    (fun a _ ↦ iqft_colQ L F dim w E M nA c h hd hlt a)
    (fun a _ ↦ iqft_colW F dim w E M nA c h hd a) hreq hrow

end Row

#verify_clean fcoef_val
#verify_clean iqft_decode
#verify_clean iqft_fold_of_facts
#verify_clean iqft_block
#verify_clean iqft_encode
#verify_clean iqft_rowAct

end FormalRV.Audit.SharedGadgets.IQFT
