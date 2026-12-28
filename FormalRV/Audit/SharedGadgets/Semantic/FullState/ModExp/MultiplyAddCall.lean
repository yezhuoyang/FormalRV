import FormalRV.Audit.SharedGadgets.Semantic.FullState.Core.WordContract
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedCall
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LoadedWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.LookupAddWords
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.PowerProductRelease
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Lookup.UnlookupRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.ModExp.MultiplyAddWords

/-!
# The `requires` and layout of `gMultiplyAddRwLoaded`

This module states the `requires` of the multiply-add pass `gMultiplyAddRwLoaded` over values
(`MAGeom`, with the body's inline record stride `maStrN`), derives the pass's layout with the target
in the other register (`ma_lay`) and window `k`'s `requires` (`ma_lwGeom`), and defines the pass's
table offset for window `k` (`maOE`, `maO_reads`).
-/

set_option autoImplicit false

/-! ### `gMultiplyAddRwLoaded`: requires, lowering, parsed call, row action -/

namespace FormalRV.Audit.SharedGadgets.FullState

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the body's inline record stride -/
def maStrN (wE wM W : Nat) : Nat :=
  2 ^ (wE + wM) - 1 + W + (2 ^ ((wE + wM) / 2) - (wE + wM) / 2 - 1) +
    (2 ^ (wE + wM - (wE + wM) / 2) - (wE + wM - (wE + wM) / 2) - 1)

theorem maStr_eq (wE wM W : Nat) : maStrN wE wM W = laM (wE + wM) W := by
  unfold maStrN laM pprM
  omega

/-- the requires, as stated, over the values -/
structure MAGeom (dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb : Nat) : Prop where
  hnW : 0 < nW
  hwM : 0 < wM
  hwE : 0 < wE
  hpass : pass < 2
  hnWc : nW = ((bits + g - 1) / g * L + wM - 1) / wM
  hnwr : nW * wM ≤ (bits + g - 1) / g * (2 * L + 1)
  hpw : pb + (bits + g - 1) / g * (2 * L + 1) ≤ wb
  hwz : wb + (bits + g - 1) / g * (2 * L + 1) ≤ az
  hze : az + nW * lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + nW * laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hL : 0 < L
  hgL : g ≤ L
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)
  hgb : g = bits
  hLb : L = bits

section MACall

variable {dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb : Nat}

theorem ma_P (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb) :
    (bits + g - 1) / g = 1 := by
  have := G.hb
  rw [G.hgb]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

theorem ma_R (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb) :
    (bits + g - 1) / g * (2 * L + 1) = 2 * bits + 1 := by
  rw [ma_P G, G.hLb, Nat.one_mul]

/-- the pass's layout: the target is the other register -/
theorem ma_lay (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb) (m : Nat) :
    MALay dim W bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
      (pb + ((m + pass) % 2) * (wb - pb)) az eb ew nW wE wM ctrl cb := by
  have hR := ma_R G
  have hpw := G.hpw
  have hwz := G.hwz
  have hnwr := G.hnwr
  refine ⟨G.hwE, G.hwM, G.hb, by omega, by omega, by omega, G.hze, G.hec, G.hcc, G.hcbd, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (m + pass) with h | h
  · have h1 : (m + pass + 1) % 2 = 1 := by omega
    rw [h, h1]
    left
    omega
  · have h1 : (m + pass + 1) % 2 = 0 := by omega
    rw [h, h1]
    right
    omega

/-- window `k`'s requires, from the pass's -/
theorem ma_lwGeom (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb) (m : Nat)
    {k : Nat} (hk : k < nW) :
    LWGeom dim W bits g L (pb + ((m + pass) % 2) * (wb - pb))
      (pb + ((m + pass + 1) % 2) * (wb - pb)) az eb ew k ctrl (cb + k * laM (wE + wM) W) wE wM := by
  have hts := (ma_lay G m).hts
  have hpw := G.hpw
  have hwz := G.hwz
  have hnwr := G.hnwr
  have hze := G.hze
  have hec := G.hec
  have hcc := G.hcc
  have hcbd := G.hcbd
  have hkw : (k + 1) * wM ≤ nW * wM := Nat.mul_le_mul_right wM hk
  have hkS : (k + 1) * lwS wE wM ≤ nW * lwS wE wM := Nat.mul_le_mul_right _ hk
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e1 : (k + 1) * lwS wE wM = k * lwS wE wM + lwS wE wM := Nat.succ_mul _ _
  have e2 : (k + 1) * wM = k * wM + wM := Nat.succ_mul k wM
  have e3 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W :=
    Nat.succ_mul _ _
  have e4 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  exact ⟨G.hwE, G.hwM, by omega, by omega, fun i hi j hj ↦ by omega, by omega, G.hec, by omega,
    by omega, by omega, G.hcd, by omega, by omega, G.hb, G.hg, G.hL, G.hgL, G.hW, G.hWP, G.hgb,
    G.hLb⟩

end MACall

/-- the pass's table offset for window `k` -/
def maOE : SExpr :=
  (((((SExpr.lit 2).mul (.var "m")).add (.var "pass")).mul (.var "numWinMul")).add
    (.var "k")).mul (.var "tSize")

/-- the four names the offset reads -/
abbrev offBinds (m pass nW tSize : Nat) : List (String × Nat) :=
  [("m", m), ("pass", pass), ("numWinMul", nW), ("tSize", tSize)]

theorem maO_value {m pass nW tSize k : Nat} (cc : Ctx) (h : Binds cc (offBinds m pass nW tSize))
    (hk : cc.lookupVar "k" = (k : ℂ)) (de : DefEnv) (fu : Nat) :
    SExpr.evalF de fu cc maOE = ((((2 * m + pass) * nW + k) * tSize : Nat) : ℂ) :=
  evalF_mul_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (h.get "m" m)))
    (valN_var _ _ _ _ _ (h.get "pass" pass))) (valN_var _ _ _ _ _ (h.get "numWinMul" nW)))
    (valN_var _ _ _ _ _ hk)) (valN_var _ _ _ _ _ (h.get "tSize" tSize))

theorem maO_reads {m pass nW tSize : Nat} (c : Ctx) (hc : Binds c (offBinds m pass nW tSize))
    (k : Nat) : ReadsAt (c.withVar "k" (k : ℂ)) maOE (((2 * m + pass) * nW + k) * tSize) := by
  have hck := hc.bind "k" (by simp) (k : ℂ)
  refine ⟨by simp [FormalRV.QParamSpec.DefCongr.SExpr.appsOf, maOE],
    fun de fu i lo ↦ ⟨?_, ?_⟩⟩
  · exact maO_value _ (hck.bind "i" (by simp) (i : ℂ))
      (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) de fu
  · exact maO_value _ ((hck.bind "i" (by simp) (i : ℂ)).bind "lo" (by simp) (lo : ℂ))
      (lk_ne _ (by decide) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _))) de fu

#verify_clean ma_lay
#verify_clean ma_lwGeom

end FormalRV.Audit.SharedGadgets.FullState
