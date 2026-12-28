import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTSpec
import FormalRV.Audit.SharedGadgets.Semantic.Readout.Fourier.ChainIdealIQFT
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Preparation.Hadamards
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTFold
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Readout.IdealIQFTRead

/-!
# The spec text of GE2021's `gIdealIQFT`, for any define table

This module states the spec of `gIdealIQFT(expWire, nE, nA)`, the inverse QFT over the `nE` exponent
wires with one read per bit, in namespace `IQFTBit`. Its ensures is the two-register transform of
`IQFT` with the exponent width named `nE`, and the state is `iqftState` at `w = 1`, `M = nE`
(`iqftState_bit`). The module proves the column's values, decodes and encodes the `requires`
(`iqfs_decode`, `iqfs_encode`), and gives the row for any table and spec carrying this text
(`iqfs_block`, `iqfs_rowAct`).
-/

set_option autoImplicit false

/-! ## GE2021's `gIdealIQFT(expWire, nE, nA)`: the spec text, for any define table

The inverse QFT over the `nE` exponent wires, one read per bit. Its ensures is the two-register
transform of `IQFT` with the exponent width named `nE` instead of `numMults·wExp`; the column
values here are `IQFT`'s with that one name changed, and the state is `iqftState` at `w = 1`,
`M = nE`. -/

namespace FormalRV.Audit.SharedGadgets.IQFTBit

open FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QftInv
open FormalRV.Audit.SharedGadgets.SemanticProof (giqft_toI_sub)
open FormalRV.Audit.SharedGadgets.IQFT (IQRLk omega_val invSqrt_val iqftState aRevE vLoE vHiE
  rev_value fullKet2_toVecF)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-! ### The spec's expressions -/

def nEE : SExpr := .var "nE"
def nBS : SExpr := nEE.sub (.var "nA")
def bRevS : SExpr :=
  .app "rev" [.app "getReg" [.var "z", (SExpr.var "expWire").add (.var "nA"), nBS], nBS]
def fcoefS : SExpr :=
  ((SExpr.lit 1).div ((SExpr.lit 2).pow nEE).sqrt).mul
    ((SExpr.omega ((aRevE.mul vLoE).neg) ((SExpr.lit 2).pow (.var "nA"))).mul
      (SExpr.omega ((bRevS.mul vHiE).neg) ((SExpr.lit 2).pow nBS)))
def fampS : SExpr := (SExpr.amp "α" (.var "z")).mul fcoefS
def foutS : SExpr := .app "setReg" [.var "z", .var "expWire", nEE, .var "v"]
def iqftQkS : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (FullState.fullKet2Body "v" nEE fampS foutS)

structure IQFTParS (cc : Ctx) (E nE nA : Nat) : Prop where
  le : cc.lookupVar "expWire" = (E : ℂ)
  lN : cc.lookupVar "nE" = (nE : ℂ)
  ln : cc.lookupVar "nA" = (nA : ℂ)

theorem iqfs_amp {c : Ctx} {E nE nA : Nat} (h : IQFTParS c E nE nA) (a : Nat → ℂ) :
    IQFTParS (ampCtx c a) E nE nA := ⟨h.le, h.lN, h.ln⟩

theorem iqfs_z {c : Ctx} {E nE nA : Nat} (h : IQFTParS c E nE nA) (z : ℂ) :
    IQFTParS (c.withVar "z" z) E nE nA :=
  ⟨lk_ne _ (by decide) h.le, lk_ne _ (by decide) h.lN, lk_ne _ (by decide) h.ln⟩

theorem iqfs_zv {c : Ctx} {E nE nA : Nat} (h : IQFTParS c E nE nA) (z v : ℂ) :
    IQFTParS ((c.withVar "z" z).withVar "v" v) E nE nA :=
  ⟨lk_ne _ (by decide) (lk_ne _ (by decide) h.le), lk_ne _ (by decide) (lk_ne _ (by decide) h.lN),
    lk_ne _ (by decide) (lk_ne _ (by decide) h.ln)⟩

/-- `iqftState` at one bit per read, with `nE · 1` written `nE` -/
theorem iqftState_bit (dim E nA nE z : Nat) :
    iqftState dim E 1 nA nE z =
      ∑ v ∈ Finset.range (2 ^ nE),
        ((Real.sqrt 2 / 2 : ℂ) ^ nE
          * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
            * ph (v / 2 ^ nA * revN (nE - nA) (getRegN z (E + nA) (nE - nA))) (nE - nA)))
          • word dim (setRegN z E nE v) := by
  simp only [iqftState, Nat.mul_one]

/-! ### The column's values -/

section Values

variable {de : DefEnv} (L : IQRLk de) {cc : Ctx} {E nE nA : Nat} (h : IQFTParS cc E nE nA)
  {z v : Nat} (hz : cc.lookupVar "z" = (z : ℂ)) (hv : cc.lookupVar "v" = (v : ℂ))

include h in
theorem ne_val (fu : Nat) : SExpr.evalF de fu cc nEE = (nE : ℂ) := valN_var _ _ _ _ _ h.lN

include h in
theorem nbS_val (fu : Nat) (hle : nA ≤ nE) :
    SExpr.evalF de fu cc nBS = ((nE - nA : Nat) : ℂ) :=
  valN_sub _ _ _ _ _ _ _ (ne_val h fu) (valN_var _ _ _ _ _ h.ln) hle

include L h hz hv in
theorem fcoefS_val (F : Nat) (hle : nA ≤ nE) :
    SExpr.evalF de (F + 3) cc fcoefS
      = (Real.sqrt 2 / 2 : ℂ) ^ nE
        * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
          * ph (v / 2 ^ nA * revN (nE - nA) (getRegN z (E + nA) (nE - nA))) (nE - nA)) := by
  have hp : ∀ fu, SExpr.evalF de fu cc ((SExpr.lit 2).pow (.var "nA")) = ((2 ^ nA : Nat) : ℂ) :=
    fun fu ↦ valN_pow _ _ _ _ _ 2 nA (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.ln)
  have hA : SExpr.evalF de (F + 3) cc aRevE = ((revN nA (getRegN z E nA) : Nat) : ℂ) :=
    rev_value L (F + 1) cc _ _ _ nA
    (getReg_value de L.get (F + 1) cc _ _ _ z E nA (valN_var _ _ _ _ _ hz)
      (valN_var _ _ _ _ _ h.le) (valN_var _ _ _ _ _ h.ln)) (valN_var _ _ _ _ _ h.ln)
  have hB : SExpr.evalF de (F + 3) cc bRevS
      = ((revN (nE - nA) (getRegN z (E + nA) (nE - nA)) : Nat) : ℂ) :=
    rev_value L (F + 1) cc _ _ _ (nE - nA)
    (getReg_value de L.get (F + 1) cc _ _ _ z (E + nA) (nE - nA) (valN_var _ _ _ _ _ hz)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.le) (valN_var _ _ _ _ _ h.ln))
      (nbS_val h _ hle)) (nbS_val h _ hle)
  rw [fcoefS, evalF_mul_any, evalF_mul_any,
    invSqrt_val _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (ne_val h _)),
    omega_val aRevE vLoE _ _ _ nA hA (valN_mod _ _ _ _ _ v _ (valN_var _ _ _ _ _ hv) (hp _)
      (Nat.two_pow_pos _)) (hp _),
    omega_val bRevS vHiE _ _ _ (nE - nA) hB
      (valN_fdiv _ _ _ _ _ v _ (valN_var _ _ _ _ _ hv) (hp _) (Nat.two_pow_pos _))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (nbS_val h _ hle))]

include L h hz hv in
theorem fampS_val (F : Nat) (hle : nA ≤ nE) :
    SExpr.evalF de (F + 3) cc fampS
      = cc.lookupAmp "α" z * ((Real.sqrt 2 / 2 : ℂ) ^ nE
        * (ph (v % 2 ^ nA * revN nA (getRegN z E nA)) nA
          * ph (v / 2 ^ nA * revN (nE - nA) (getRegN z (E + nA) (nE - nA))) (nE - nA))) := by
  have hamp : SExpr.evalF de (F + 3) cc (SExpr.amp "α" (.var "z"))
      = cc.lookupAmp "α" (toN (SExpr.evalF de (F + 3) cc (.var "z"))) := by
    simp only [SExpr.evalF]
  rw [fampS, evalF_mul_any, hamp, valN_toN (valN_var _ _ _ _ _ hz), fcoefS_val L h hz hv F hle]

include L h hz hv in
theorem foutS_val (F : Nat) :
    SExpr.evalF de (F + 3) cc foutS = (setRegN z E nE v : ℂ) :=
  setReg_value de L.set (F + 2) cc _ _ _ _ z E nE v (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ h.le) (ne_val h _) (valN_var _ _ _ _ _ hv)

end Values

/-! ### The requires -/

theorem iqfs_evals {de : DefEnv} {fu : Nat} {cc : Ctx} {E nE nA dim : Nat}
    (h : IQFTParS cc E nE nA) (hd : cc.lookupVar "dim" = (dim : ℂ)) :
    toI (SExpr.evalF de fu cc (SExpr.lit 0)) = (0 : ℤ) ∧
      toI (SExpr.evalF de fu cc (SExpr.var "nA")) = (nA : ℤ) ∧
      toI (SExpr.evalF de fu cc (SExpr.var "dim")) = (dim : ℤ) ∧
      toI (SExpr.evalF de fu cc ((SExpr.var "expWire").add nEE)) = ((E + nE : Nat) : ℤ) ∧
      toI (SExpr.evalF de fu cc nBS) = (nE : ℤ) - (nA : ℤ) := by
  have e0 : toI (SExpr.evalF de fu cc (SExpr.lit 0)) = (0 : ℤ) := by
    rw [evalF_lit_any]; exact toI_natCast 0
  have enA : toI (SExpr.evalF de fu cc (SExpr.var "nA")) = (nA : ℤ) := by
    rw [valN_var _ _ _ _ _ h.ln]; exact toI_natCast nA
  have edim : toI (SExpr.evalF de fu cc (SExpr.var "dim")) = (dim : ℤ) := by
    rw [valN_var _ _ _ _ _ hd]; exact toI_natCast dim
  have eHI : toI (SExpr.evalF de fu cc ((SExpr.var "expWire").add nEE))
      = ((E + nE : Nat) : ℤ) := by
    rw [evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.le) (ne_val h _)]; exact toI_natCast _
  have eNB : toI (SExpr.evalF de fu cc nBS) = (nE : ℤ) - (nA : ℤ) := by
    have hsub : SExpr.evalF de fu cc nBS
        = SExpr.evalF de fu cc nEE - SExpr.evalF de fu cc (SExpr.var "nA") := by
      conv_lhs => rw [nBS, SExpr.evalF]
    rw [hsub, ne_val h fu, valN_var _ _ _ _ _ h.ln, giqft_toI_sub]
  exact ⟨e0, enA, edim, eHI, eNB⟩

theorem iqfs_decode {de : DefEnv} {fu : Nat} {cc : Ctx} {E nE nA dim : Nat}
    (h : IQFTParS cc E nE nA) (hd : cc.lookupVar "dim" = (dim : ℂ))
    (c1 : SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")))
    (c2 : SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) nBS))
    (c3 : SProp'.holds de fu cc (SProp'.cmp CmpOp.le nBS (SExpr.var "nA")))
    (c4 : SProp'.holds de fu cc
      (SProp'.cmp CmpOp.le ((SExpr.var "expWire").add nEE) (SExpr.var "dim"))) :
    0 < nA ∧ nA < nE ∧ nE - nA ≤ nA ∧ E + nE ≤ dim := by
  obtain ⟨e0, enA, edim, eHI, eNB⟩ := iqfs_evals (de := de) (fu := fu) h hd
  have h1 : 0 < nA := by
    have hx : (0 : ℤ) < (nA : ℤ) := by rw [← e0, ← enA]; exact c1
    omega
  have h2 : nA < nE := by
    have hx : (0 : ℤ) < (nE : ℤ) - (nA : ℤ) := by rw [← e0, ← eNB]; exact c2
    omega
  have h3 : nE - nA ≤ nA := by
    have hx : (nE : ℤ) - (nA : ℤ) ≤ (nA : ℤ) := by rw [← eNB, ← enA]; exact c3
    omega
  have h4 : E + nE ≤ dim := by
    have hx : ((E + nE : Nat) : ℤ) ≤ (dim : ℤ) := by rw [← edim, ← eHI]; exact c4
    omega
  exact ⟨h1, h2, h3, h4⟩

theorem iqfs_encode {de : DefEnv} {fu : Nat} {cc : Ctx} {E nE nA dim : Nat}
    (h : IQFTParS cc E nE nA) (hd : cc.lookupVar "dim" = (dim : ℂ)) (h1 : 0 < nA)
    (h2 : nA < nE) (h3 : nE - nA ≤ nA) (h4 : E + nE ≤ dim) :
    SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) (SExpr.var "nA")) ∧
      SProp'.holds de fu cc (SProp'.cmp CmpOp.lt (SExpr.lit 0) nBS) ∧
      SProp'.holds de fu cc (SProp'.cmp CmpOp.le nBS (SExpr.var "nA")) ∧
      SProp'.holds de fu cc
        (SProp'.cmp CmpOp.le ((SExpr.var "expWire").add nEE) (SExpr.var "dim")) := by
  obtain ⟨e0, enA, edim, eHI, eNB⟩ := iqfs_evals (de := de) (fu := fu) h hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · show toI _ < toI _
    rw [e0, enA]; omega
  · show toI _ < toI _
    rw [e0, eNB]; omega
  · show toI _ ≤ toI _
    rw [eNB, enA]; omega
  · show toI _ ≤ toI _
    rw [eHI, edim]; push_cast; omega

/-! ### The row, for any table and spec carrying this text -/

section Row

variable {de : DefEnv} (L : IQRLk de) (b : SpecBlock) (hbind : b.binders = [("α", none)])
  (hA : b.assumes = some { ket := fullKet (.var "z") }) (hE : b.ensures = some { ket := iqftQkS })

include L in
theorem iqfs_colQ (F dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlt : nA < nE) (a : Nat → ℂ) :
    Ket.toVec de (F + 3) (ampCtx c a) dim (.sum "z" ((SExpr.lit 2).pow (.var "dim"))
      (FormalRV.Audit.SharedGadgets.FullState.fullKet2Body "v" nEE fampS foutS)) =
      outKet dim (iqftState dim E 1 nA nE) a := by
  have hp := fun (z v : Nat) ↦ iqfs_zv (iqfs_amp h a) (z : ℂ) (v : ℂ)
  rw [fullKet2_toVecF de (F + 3) dim (ampCtx c a) "v" nEE fampS foutS nE _ _ (by decide)
    hd (fun z ↦ ne_val (iqfs_z (iqfs_amp h a) (z : ℂ)) _)
    (fun z v ↦ fampS_val L (hp z v) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
      (lookupVar_withVar_shadows _ _ _) F (by omega))
    (fun z v ↦ foutS_val L (hp z v) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))
      (lookupVar_withVar_shadows _ _ _) F)]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [ampCtx_amp, iqftState_bit]

theorem iqfs_colW {de : DefEnv} (F dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (a : Nat → ℂ) :
    restWires dim (Ket.wires de (F + 3) (ampCtx c a) (.sum "z" ((SExpr.lit 2).pow (.var "dim"))
      (FormalRV.Audit.SharedGadgets.FullState.fullKet2Body "v" nEE fampS foutS))) = [] :=
  FormalRV.Audit.SharedGadgets.FullState.fullKet2_wires de (F + 3) dim _ "v" _ _ _ nE (by decide) hd
    (ne_val (iqfs_z (iqfs_amp h a) (0 : ℂ)) _)

include L hA hE hbind in
theorem iqfs_block (F dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hfacts : ∀ a, SProp'.holds de (F + 3) (ampCtx c a) b.requires →
      0 < nA ∧ nA < nE ∧ nE - nA ≤ nA ∧ E + nE ≤ dim)
    (C : BaseCom dim)
    (hact : 0 < nA → nA < nE → nE - nA ≤ nA → E + nE ≤ dim →
      PairAction C id (iqftState dim E 1 nA nE)) :
    Block b de (F + 3) c dim C := by
  refine block_of_pairActionR b de (F + 3) dim c C (.var "z")
    (FullState.fullKet2Body "v" nEE fampS foutS) id (iqftState dim E 1 nA nE)
    hbind hA hE hd ?_ ?_ ?_ ?_
  · intro a _ z
    exact valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _)
  · intro a hr
    obtain ⟨_, hlt, _, _⟩ := hfacts a hr
    exact iqfs_colQ L F dim E nE nA c h hd hlt a
  · intro a _
    exact iqfs_colW F dim E nE nA c h hd a
  · intro a hr
    obtain ⟨h1, h2, h3, h4⟩ := hfacts a hr
    exact hact h1 h2 h3 h4

include L hA hE hbind in
/-- the row's pair action, read from the row alone -/
theorem iqfs_rowAct (F dim E nE nA : Nat) (c : Ctx) (h : IQFTParS c E nE nA)
    (hd : c.lookupVar "dim" = (dim : ℂ)) (hlt : nA < nE)
    (hreq : ∀ a, SProp'.holds de (F + 3) (ampCtx c a) b.requires)
    (C : BaseCom dim) (hrow : Block b de (F + 3) c dim C) :
    PairAction C id (iqftState dim E 1 nA nE) :=
  pairAction_of_blockR b de (F + 3) dim c C (.var "z")
    (FullState.fullKet2Body "v" nEE fampS foutS) id (iqftState dim E 1 nA nE)
    hbind hA hE hd (fun _ _ _ ↦ valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
    (fun a _ ↦ iqfs_colQ L F dim E nE nA c h hd hlt a)
    (fun a _ ↦ iqfs_colW F dim E nE nA c h hd a) hreq hrow

end Row

#verify_clean iqftState_bit
#verify_clean fcoefS_val
#verify_clean iqfs_decode
#verify_clean iqfs_encode
#verify_clean iqfs_block
#verify_clean iqfs_rowAct

end FormalRV.Audit.SharedGadgets.IQFTBit
