import FormalRV.Audit.CainXu2026.Semantic.FullState.ModExp.MultiplyAdd
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplicationRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow

/-!
# Cain–Xu `cxMultiplication`: the two passes

This module proves the full-state row of `cxMultiplication` from its two passes' rows only. It
states the spec, decodes and encodes the `requires` (`mulx_geom`, `mulx_req`), carries the clear
band through the passes (`mulx_anz0`, `mulx_anz1`) and lowers the call (`mulx_lower`). It evaluates
Cain–Xu's one-piece two-pass words (`multiplication_lookup`, `multiplication_value`,
`mulx_post_value`) and proves the row `mulx_parsedCall` and its marginal action `mulx_rowAction`.
`ModExp` builds on it.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `cxMultiplication`: the two passes

GE2021's `gMultiplicationRwLoaded` with the runway adder's ancilla band clear on every word. Its
row is GE2021's `mul_chainV` at the precomposition `v = clear anzBase`, each pass entering
through `max_rowAction`. -/

namespace FormalRV.Audit.CainXu2026.Multiplication

open FormalRV.Audit.CainXu2026 FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (MulGeom MAGeom mul_lay mul_maGeom lwS laM maPreN maQN
  maClrN mulQN mulX1 mulPreEc mulQEc mulHI mulBindsC maW_value mul_chainV mul_adm0 mul_adm1 mul_fI1
  mul_fO1 mul_final maO_value maO_reads UNLTable readsAt_add bandFrame_setRegN BandFrame)
open FormalRV.Audit.GidneyEkera2021.FullState (mulPreEc_valueD mulHI_valueCD maNZ_valueD tbar_decode
  tbar_encode)
open FormalRV.Audit.SharedGadgets.FullState.BandFrame (comp)
open FormalRV.Audit.CainXu2026.CxFullLeaves
  (new_regWidth_lookup new_pieceCount_lookup new_ceilDiv_lookup)
open FormalRV.Audit.CainXu2026.LookupAddLoaded (cx_lwBuild)
open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)
open FormalRV.Audit.CainXu2026.LookupAdd (anzE anzBinds anzE_value)
open FormalRV.Audit.CainXu2026.MultiplyAdd (maxBinds MaFacts cxStrN cxStr_eq toCx cx_setReg_lookup)
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (passSumN updateN mulPN mulWN)
open FormalRV.Audit.GidneyEkera2021.FullState (maClrEc_valueD new_getReg_lookup new_setReg_lookup)
open FormalRV.Audit.SharedGadgets.FullState (maClrEc maNZE mulArgsc mulNRE lwWE)
open Matrix

/-! ### The spec -/

qparmspec_def sMULx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxMultiplication"

theorem mulx_binders : sMULx.binders = [("α", none)] := rfl
theorem mulx_assumes : sMULx.assumes = some { ket := fullKet (mulPreEc "ctrlIdx" anzE) } := rfl
theorem mulx_ensures :
    sMULx.ensures = some { ket := gapKet (.var "cb") mulHI (mulQEc "ctrlIdx" anzE) } := rfl

abbrev mulxBinds (dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("lg", lg), ("pBase", pb), ("wBase", wb), ("anzBase", anz),
    ("addrZone", az), ("eBase", eb), ("eWin", ew), ("m", m), ("numWinMul", nW),
    ("tSize", tSize), ("ctrlIdx", ctrl), ("cb", cb)]

/-! ### The requires, decoded and encoded -/

section Req

variable {dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb : Nat}

theorem mulx_geom (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (mulxBinds dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sMULx.requires) :
    MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb ∧
      (∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb) ∧
      MaFacts wE wM bits g L lg wb anz az := by
  obtain ⟨h1, h2, h3, h4, h5, hfit, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (mulBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb) :=
    hc.mono (by simp)
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h15
  have hwM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h2
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_regWidth_lookup
    new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hpc := pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    new_pieceCount_lookup new_ceilDiv_lookup
    (F + 1) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _) hg
  have hcd := ceilDiv_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_ceilDiv_lookup
    (F + 3) c _ _ _ wM
    (evalF_mul_nat _ _ _ _ _ _ _ hpc (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) hwM
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  have h7' := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _)
    hrw) (v _ _ _ (hc.get "anzBase" anz) _) h7
  have h8' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _)
    hrw) (v _ _ _ (hc.get "addrZone" az) _) h8
  have hL2 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL h16
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) h1, hwM,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h3,
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hnv _) (v _ _ _ (hc.get "wMul" wM) _))
      hrw h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h6,
    by omega,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _)
      (maNZ_valueD _ cx_lwBuild (F + 1) c (hc.get "numWinMul" nW)
      (hc.get "wExp" wE) (hc.get "wMul" wM))) (v _ _ _ (hc.get "eBase" eb) _) h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _)))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h10,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      h11,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      h12,
    le_of_holds _ _ _ _ _ _ _ (mulHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _)
      h13,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h14, hg,
    by omega, le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL h17,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h20,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_pieceCount_lookup
        new_ceilDiv_lookup
          (F + 2) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _)
          hg)) h21,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) h22,
    eq_of_holds _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) h23⟩, ?_, ?_,
    hL2, le_of_holds _ _ _ _ _ _ _ vp vL h18,
    lt_of_holds _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) h19,
      h7', h8',
    le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit⟩
  · intro p hp k hk a ha
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m p nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    have e24 := h24 p (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
      (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e24 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        (((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx
  · intro p hp k hk
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m p nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact tbar_decode F ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr
      ((LookupAdd.cx_pfHolds (F + 4) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
        FormalRV.Audit.SharedGadgets.FullState.tbarLaw, FormalRV.Audit.SharedGadgets.FullState.maOE,
        FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mpr
        (h25 p (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
          (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)))

theorem mulx_req (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (mulxBinds dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sMULx.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (mulBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb) :=
    hc.mono (by simp)
  obtain ⟨hL2, hlo, hhi, h7', h8', hfit⟩ := hR
  have hrw := regWidth_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_regWidth_lookup
    new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have hpc := pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    new_pieceCount_lookup new_ceilDiv_lookup
    (F + 1) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _) G.hg
  have hcd := ceilDiv_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_ceilDiv_lookup
    (F + 3) c _ _ _ wM
    (evalF_mul_nat _ _ _ _ _ _ _ hpc (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) G.hwM
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  have vL := v _ _ _ (hc.get "pieceLen" L) (F + 4)
  have vp := valN_pow FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c _ _ 2 lg
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "lg" lg) _)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) G.hnW, holds_lt _ _ _ _ _ _ _
    (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_eq _ _ _ _ _ _ _ (hnv _) hcd G.hnWc,
    holds_le _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hnv _) (v _ _ _ (hc.get "wMul" wM) _))
      hrw G.hnwr,
    holds_le _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) G.hpw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "anzBase" anz) _) h7',
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _) hrw)
      (v _ _ _ (hc.get "addrZone" az) _) h8',
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _)
      (maNZ_valueD _ cx_lwBuild (F + 1) c (hc.get "numWinMul" nW)
      (hc.get "wExp" wE) (hc.get "wMul" wM))) (v _ _ _ (hc.get "eBase" eb) _) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _)))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) G.hec,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      G.hcc,
    holds_le _ _ _ _ _ _ _ (mulHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _)
      G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL hL2,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL G.hgL,
    holds_le _ _ _ _ _ _ _ vp vL hlo,
    holds_lt _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) hhi,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_pieceCount_lookup
        new_ceilDiv_lookup
          (F + 2) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _)
          G.hg)) G.hWP,
    holds_eq _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) G.hgb,
    holds_eq _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) G.hLb, ?_, ?_⟩
  · intro p hp k hk a ha
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m p nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        (((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _))
        (hTW p hp k hk a ha)⟩
  · intro p hp k hk
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m p nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact (LookupAdd.cx_pfHolds (F + 4) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
      FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mp
      (tbar_encode F ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide)) (maO_reads (m := m) (pass := p) (nW := nW)
        (tSize := tSize) _ (hcp.mono (by simp)) k) harrT harr (hTab p hp k hk))

end Req

/-! ### The clear band through the passes -/

section Anz

variable {dim W bits g L pb wb az eb ew nW wE wM ctrl cb m tSize anz : Nat} {T : Nat → Nat}

theorem mulx_anz0 (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb)
    (h8 : wb + (bits + g - 1) / g * (2 * L + 1) ≤ anz)
    (h9 : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az) (z : Nat) :
    setRegN (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) anz
        ((bits + g - 1) / g * (2 * L + 1)) 0 =
      maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) := by
  have hR := FullState.ma_R (mul_maGeom G (p := 0) (by norm_num) le_rfl (by
    have := G.hcbd
    have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
    omega))
  have hze := G.hze
  have hec := G.hec
  have hcc := G.hcc
  have hpw := G.hpw
  apply setRegN_zero_self
  intro S hS
  simp (disch := omega) only [maPreN, maClrN, testBit_setRegN_out, testBit_setRegN_in,
    Nat.zero_testBit]

theorem mulx_anz1 (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb)
    (h8 : wb + (bits + g - 1) / g * (2 * L + 1) ≤ anz)
    (h9 : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az) (z : Nat) :
    setRegN (mulX1 T bits pb wb (pb + ((m + 0 + 1) % 2) * (wb - pb))
        (pb + ((m + 0) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W)
        (eb + ew * wE) m nW tSize wE wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) anz
        ((bits + g - 1) / g * (2 * L + 1)) 0 =
      mulX1 T bits pb wb (pb + ((m + 0 + 1) % 2) * (wb - pb)) (pb + ((m + 0) % 2) * (wb - pb))
        az (nW * lwS wE wM) ctrl cb (laM (wE + wM) W) (eb + ew * wE) m nW tSize wE wM
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) := by
  have hR := FullState.ma_R (mul_maGeom G (p := 0) (by norm_num) le_rfl (by
    have := G.hcbd
    have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
    omega))
  have hze := G.hze
  have hec := G.hec
  have hcc := G.hcc
  have hpw := G.hpw
  have htg : pb + ((m + 0 + 1) % 2) * (wb - pb) ≤ wb := by
    rcases Nat.mod_two_eq_zero_or_one (m + 0 + 1) with h | h <;> rw [h] <;> omega
  generalize pb + ((m + 0 + 1) % 2) * (wb - pb) = tg at htg ⊢
  generalize pb + ((m + 0) % 2) * (wb - pb) = sr
  apply setRegN_zero_self
  intro S hS
  simp (disch := omega) only [mulX1, maQN, maPreN, maClrN, testBit_setRegN_out,
    testBit_setRegN_in, Nat.zero_testBit]

end Anz

/-! ### The lowering -/

theorem mulx_lower (dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb G : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) (C0 C1 : BaseCom dim)
    (h0 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env (Circ.call "cxMultiplyAdd"
      [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
        .lit az, .lit eb, .lit ew, .lit m, .lit 0, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some C0)
    (h1 : (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env (Circ.call "cxMultiplyAdd"
      [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
        .lit az, .lit eb, .lit ew, .lit m, .lit 1, .lit nW, .lit tSize, .lit ctrl,
        .lit (cb + nW * cxStrN wE wM W)] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C1) :
    (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 41) env
      (Circ.call "cxMultiplication"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit eb, .lit ew, .lit m, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 = some (Com.useq C0 C1) := by
  have he : elabAt cxGadgets aenv (G + 6 * (wE + wM) + 41) env
      (Circ.call "cxMultiplication"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit eb, .lit ew, .lit m, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM) =
      .seq (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env (Circ.call "cxMultiplyAdd"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit eb, .lit ew, .lit m, .lit 0, .lit nW, .lit tSize, .lit ctrl, .lit cb]
          MapExpr.idM))
        (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env (Circ.call "cxMultiplyAdd"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb,
            .lit anz, .lit az, .lit eb, .lit ew, .lit m, .lit 1, .lit nW, .lit tSize, .lit ctrl,
            .lit (cb + nW * cxStrN wE wM W)] MapExpr.idM)) := rfl
  rw [he]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ h0 h1

/-! ### The define table and the row's values

The row is proved at CainXu's own table `cxNewDefs`; the `requires` reads only defines CainXu
shares with GE2021, and the post word reads CainXu's one-piece `geMulP` and `geMulW`. -/

/-! ### CainXu's one-piece multiplication passes -/

private def passExpr (y : SExpr) (pass : Nat) : SExpr :=
  .app "gePassSum" [.var "wExp", .var "wMul", y, .var "e", .var "m", .lit pass,
    .var "numWinMul", .var "tSize"]

private def updateExpr (x y : SExpr) (pass : Nat) : SExpr :=
  .mod (.add x (passExpr y pass)) (.pow (.lit 2) (.var "bits"))

private def mulPBody : SExpr :=
  .iteCmp .eq (.mod (.var "m") (.lit 2)) (.lit 0)
    (updateExpr (.var "x") (updateExpr (.var "y") (.var "x") 0) 1)
    (updateExpr (.var "x") (.var "y") 0)

private def mulWBody : SExpr :=
  .iteCmp .eq (.mod (.var "m") (.lit 2)) (.lit 0)
    (updateExpr (.var "y") (.var "x") 0)
    (updateExpr (.var "y") (updateExpr (.var "x") (.var "y") 0) 1)

/-- CainXu's source keeps the one-piece two-pass words, with this argument order. -/
theorem multiplication_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p ↦ p.1 == "geMulP") = some ("geMulP",
      { params := ["bits", "wExp", "wMul", "x", "y", "e", "m", "numWinMul", "tSize"]
        body := mulPBody }) ∧
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p ↦ p.1 == "geMulW") = some ("geMulW",
      { params := ["bits", "wExp", "wMul", "x", "y", "e", "m", "numWinMul", "tSize"]
        body := mulWBody }) := ⟨rfl, rfl⟩

private def mulCtx (c : Ctx) (n we wm x y e m count ts : Nat) : Ctx :=
  { c with vars := [("bits", (n : ℂ)), ("wExp", (we : ℂ)), ("wMul", (wm : ℂ)),
    ("x", (x : ℂ)), ("y", (y : ℂ)), ("e", (e : ℂ)), ("m", (m : ℂ)),
    ("numWinMul", (count : ℂ)), ("tSize", (ts : ℂ))] ++ c.vars }

private theorem mul_body_values (F : Nat) (c : Ctx) (n we wm x y e m count ts : Nat)
    (T : Nat → Nat) (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2)
    (mulCtx c n we wm x y e m count ts) mulPBody = (mulPN n we wm x y e m count ts T : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2)
    (mulCtx c n we wm x y e m count ts) mulWBody = (mulWN n we wm x y e m count ts T : ℂ) := by
  let c' := mulCtx c n we wm x y e m count ts
  have hv (f : Nat) (s : String) (v : Nat) (h : c'.lookupVar s = (v : ℂ)) :=
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' s v h
  have hu (f : Nat) (X Y : SExpr) (xx yy pass : Nat)
      (hx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (f + 1) c' X = (xx : ℂ))
      (hy : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' Y = (yy : ℂ)) :
      SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (f + 1) c'
        (updateExpr X Y pass) = (updateN n we wm xx yy e m pass count ts T : ℂ) := by
    apply valN_mod
    · apply evalF_add_nat _ _ _ _ _ xx (passSumN we wm yy e m pass count ts T) hx
      apply FormalRV.Audit.CainXu2026.MultiplyAdd.pass_sum_value
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact hy
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact evalF_lit_any _ _ _ _
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
      · exact hT
    · exact valN_pow _ _ _ _ _ 2 n (evalF_lit_any _ _ _ _)
        (hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar]))
    · exact Nat.two_pow_pos _
  have hx (f : Nat) : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' (.var "x") =
    (x : ℂ) :=
    hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
  have hy (f : Nat) : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c' (.var "y") =
    (y : ℂ) :=
    hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])
  have hm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c'
    (.mod (.var "m") (.lit 2)) = ((m % 2 : Nat) : ℂ) := valN_mod _ _ _ _ _ m 2
        (hv _ _ _ (by simp [c', mulCtx, Ctx.lookupVar])) (evalF_lit_any _ _ _ _) (by omega)
  constructor
  · apply valN_iteCmp_eq _ _ _ _ _ _ _ (m % 2) 0 _ hm (evalF_lit_any _ _ _ _)
    · intro h
      simp only [mulPN, h, ite_true]
      exact hu (F + 1) _ _ _ _ 1 (hx _) (hu F _ _ _ _ 0 (hy _) (hx _))
    · intro h
      simp only [mulPN, h, ite_false]
      exact hu (F + 1) _ _ _ _ 0 (hx _) (hy _)
  · apply valN_iteCmp_eq _ _ _ _ _ _ _ (m % 2) 0 _ hm (evalF_lit_any _ _ _ _)
    · intro h
      simp only [mulWN, h, ite_true]
      exact hu (F + 1) _ _ _ _ 0 (hy _) (hx _)
    · intro h
      simp only [mulWN, h, ite_false]
      exact hu (F + 1) _ _ _ _ 1 (hy _) (hu F _ _ _ _ 0 (hx _) (hy _))

/-- Both two-pass words have constant application depth three. -/
theorem multiplication_value (F : Nat) (c : Ctx) (N WE WM X Y E M C S : SExpr)
    (n we wm x y e m count ts : Nat) (T : Nat → Nat)
    (hn : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c N = (n : ℂ))
    (hwe : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WE = (we : ℂ))
    (hwm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WM = (wm : ℂ))
    (hx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c X = (x : ℂ))
    (hy : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c Y = (y : ℂ))
    (he : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c E = (e : ℂ))
    (hm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c M = (m : ℂ))
    (hc : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c C = (count : ℂ))
    (hs : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c S = (ts : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c
    (.app "geMulP" [N, WE, WM, X, Y, E, M, C, S]) = (mulPN n we wm x y e m count ts T : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 3) c
    (.app "geMulW" [N, WE, WM, X, Y, E, M, C, S]) = (mulWN n we wm x y e m count ts T : ℂ) := by
  have h := mul_body_values F c n we wm x y e m count ts T hT
  constructor
  · conv_lhs => rw [SExpr.evalF]
    rw [multiplication_lookup.1]
    change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) { c with vars :=
      [("bits", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c N),
        ("wExp", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WE),
        ("wMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WM),
        ("x", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c X),
        ("y", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c Y),
        ("e", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c E),
        ("m", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c M),
        ("numWinMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c C),
        ("tSize", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c S)] ++
          c.vars } mulPBody = _
    simpa only [hn, hwe, hwm, hx, hy, he, hm, hc, hs] using! h.1
  · conv_lhs => rw [SExpr.evalF]
    rw [multiplication_lookup.2]
    change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) { c with vars :=
      [("bits", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c N),
        ("wExp", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WE),
        ("wMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c WM),
        ("x", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c X),
        ("y", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c Y),
        ("e", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c E),
        ("m", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c M),
        ("numWinMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c C),
        ("tSize", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2) c S)] ++
          c.vars } mulWBody = _
    simpa only [hn, hwe, hwm, hx, hy, he, hm, hc, hs] using! h.2

/-- the post word at CainXu's table: the two registers hold the two passes' words -/
theorem mulx_post_value (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (mulBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc anzE =
    (z : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 8) cc
    (mulQEc "ctrlIdx" anzE) =
      (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM z : ℂ) := by
  have vc := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc s x hs
  have hgr := (cx_lwBuild "getReg" (by simp [FormalRV.Audit.SharedGadgets.FullState.lwBuild,
    FormalRV.Audit.SharedGadgets.FullState.laBuild])).symm.trans new_getReg_lookup
  have hPW := fun (fu : Nat) (hfu : F ≤ fu) ↦ multiplication_value fu cc _ _ _ _ _ _ _ _ _
    bits wE wM (getRegN z pb bits) (getRegN z wb bits) (getRegN z (eb + ew * wE) wE) m nW tSize T
    (vc _ _ (h.get "bits" bits) _) (vc _ _ (h.get "wExp" wE) _) (vc _ _ (h.get "wMul" wM) _)
    (getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (fu + 1) cc _ _ _ z pb bits
      (hZ _ (by omega)) (vc _ _ (h.get "pBase" pb) _) (vc _ _ (h.get "bits" bits) _))
    (getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (fu + 1) cc _ _ _ z wb bits
      (hZ _ (by omega)) (vc _ _ (h.get "wBase" wb) _) (vc _ _ (h.get "bits" bits) _))
    (getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (fu + 1) cc _ _ _ z
      (eb + ew * wE) wE (hZ _ (by omega))
      (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew) (h.get "wExp" wE))
      (vc _ _ (h.get "wExp" wE) _))
    (vc _ _ (h.get "m" m) _) (vc _ _ (h.get "numWinMul" nW) _) (vc _ _ (h.get "tSize" tSize) _)
    harrT
  have hclr : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) cc
    (maClrEc "ctrlIdx" anzE) = (maClrN bits pb wb az (nW * lwS wE wM) ctrl z : ℂ) :=
    maClrEc_valueD _ cx_lwBuild F cc (h.mono (by simp)) hZ
  exact setReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (cx_setReg_lookup.trans new_setReg_lookup) (F + 7) cc _ _ _ _ _ wb bits _
    (setReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
      (cx_setReg_lookup.trans new_setReg_lookup) (F + 6) cc
      _ _ _ _ _ pb bits _ hclr (vc _ _ (h.get "pBase" pb) _) (vc _ _ (h.get "bits" bits) _)
      (hPW (F + 3) (by omega)).1)
    (vc _ _ (h.get "wBase" wb) _) (vc _ _ (h.get "bits" bits) _) (hPW (F + 4) (by omega)).2

theorem mulx_values (F : Nat) (c : Ctx)
    {dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb : Nat} {T : Nat → Nat}
    (hc : Binds c (mulxBinds dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hg : 0 < g) (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12)
    ((ampCtx c a).withVar "z" (z : ℂ)) (mulPreEc "ctrlIdx" anzE) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12)
    ((ampCtx c a).withVar "z" (z : ℂ)) (mulQEc "ctrlIdx" anzE) =
      (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12)
    ((ampCtx c a).withVar "z" (z : ℂ)) mulHI = ((cb + 2 * nW * laM (wE + wM) W : Nat) : ℂ) := by
  have hx := hc.word (by simp) a z
  have hs : Binds ((ampCtx c a).withVar "z" (z : ℂ))
      (mulBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m nW tSize ctrl cb) :=
    hx.mono (by simp)
  have hZ := anzE_value (bits := bits) (g := g) (L := L) (anz := anz) F _ (hx.mono (by simp))
    (wordVar c a z) hg
  exact ⟨fuel_cast (mulPreEc_valueD _ cx_lwBuild (F + 5) _ hs (fun fu h ↦ hZ fu (by omega)))
      (by omega),
    fuel_cast (mulx_post_value (F + 4) _ hs harrT hZ) (by omega),
    fuel_cast (mulHI_valueCD _ cx_lwBuild (F + 8) _ hs) (by omega)⟩

/-! ### The parsed call and its row -/

/-- **`cxMultiplication`, the parsed call and its row**, from its two passes' rows only. -/
theorem mulx_parsedCall
    (F G dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mulxBinds dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 41) eenv
        (Circ.call "cxMultiplication"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb,
            .lit anz, .lit az, .lit eb, .lit ew, .lit m, .lit nW, .lit tSize, .lit ctrl, .lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12) c dim C := by
  have b0 : Binds (bindCtx c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m 0 nW tSize
      ctrl cb)) (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m 0 nW tSize ctrl cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b1 : Binds (bindCtx c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m 1 nW tSize
      ctrl (cb + nW * laM (wE + wM) W))) (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m 1
        nW tSize ctrl (cb + nW * laM (wE + wM) W)) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C0, l0, r0⟩ := MultiplyAdd.max_parsedCall F G dim wE wM W bits g L lg pb wb anz az eb ew m
      0
    nW tSize ctrl cb T tb _ b0 aenv hT htb harrT harr eenv venv
  obtain ⟨C1, l1, r1⟩ := MultiplyAdd.max_parsedCall F G dim wE wM W bits g L lg pb wb anz az eb ew m
      1
    nW tSize ctrl (cb + nW * laM (wE + wM) W) T tb _ b1 aenv hT htb harrT harr eenv venv
  refine ⟨_, mulx_lower dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb G aenv eenv
    venv C0 C1 l0 (by rw [cxStr_eq]; exact l1), ?_⟩
  have hB : Block sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12) c dim
    (Com.useq C0 C1) := by
    by_cases hG : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb ∧
        (∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
          T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
        (∀ p, p < 2 → ∀ k, k < nW →
          UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
            T tb) ∧
        MaFacts wE wM bits g L lg wb anz az
    · obtain ⟨G0, hTW, hTab, hMF⟩ := hG
      have ⟨hL2, hlo, hhi, h8, h9, _⟩ := hMF
      have hazd : anz + (bits + g - 1) / g * (2 * L + 1) ≤ dim := by
        have := G0.hze; have := G0.hec; have := G0.hcd; omega
      have LY := mul_lay G0 m
      have hcbd := G0.hcbd
      have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
      have MG0 := mul_maGeom G0 (p := 0) (by norm_num) le_rfl (by omega)
      have MG1 := mul_maGeom G0 (p := 1) (by norm_num) (cbp := cb + nW * laM (wE + wM) W)
        (by omega) (by omega)
      have m0 := MultiplyAdd.max_rowAction F dim wE wM W bits g L lg pb wb anz az eb ew m 0 nW tSize
        ctrl cb T tb _ b0 harrT harr MG0 (fun k hk a ha ↦ hTW 0 (by norm_num) k hk a ha)
        (fun k hk ↦ hTab 0 (by norm_num) k hk) hMF C0 r0
      have m1 := MultiplyAdd.max_rowAction F dim wE wM W bits g L lg pb wb anz az eb ew m 1 nW tSize
        ctrl (cb + nW * laM (wE + wM) W) T tb _ b1 harrT harr MG1
        (fun k hk a ha ↦ hTW 1 (by norm_num) k hk a ha) (fun k hk ↦ hTab 1 (by norm_num) k hk)
        hMF C1 r1
      rw [show (m + 1 + 1) % 2 = (m + 0) % 2 by omega,
        show (m + 1) % 2 = (m + 0 + 1) % 2 by omega] at m1
      have := G0.hze
      have := G0.hec
      have := G0.hcc
      have hbf : BandFrame (fun z ↦ setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) cb
          (cb + nW * laM (wE + wM) W) :=
        bandFrame_setRegN _ _ 0 cb _ (Or.inl (by omega))
      have a0 := mulx_anz0 (W := W) (eb := eb) (ew := ew) (wE := wE) (wM := wM) (ctrl := ctrl)
        (cb := cb) (nW := nW) G0 h8 h9
      have a1 := mulx_anz1 (T := T) (m := m) (tSize := tSize) G0 h8 h9
      exact block_of_gapState sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
        (F + 12) dim c _ (mulPreEc "ctrlIdx" anzE) (.var "cb") mulHI (mulQEc "ctrlIdx" anzE)
        (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
          (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
        (fun z ↦ mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM
          (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + 2 * nW * laM (wE + wM) W) mulx_binders mulx_assumes mulx_ensures
        (hc.get "dim" dim) (by omega) hcbd
        (fun g' _ z ↦ (mulx_values F c hc harrT G0.hg g' z).1)
        (fun g' _ z ↦ (mulx_values F c hc harrT G0.hg g' z).2.1)
        (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
        (fun g' _ z ↦ (mulx_values F c hc harrT G0.hg g' z).2.2)
        (fun g' _ ↦ mul_chainV LY C0 C1 _ _ _ _ m0 m1 (hbf.comp (mul_fI1 LY))
          (hbf.comp (mul_fO1 LY))
          (fun x _ _ q hq1 hq2 ↦ by
            show (setRegN _ (cb + nW * laM (wE + wM) W) _ 0).testBit q = false
            rw [testBit_setRegN_in hq1 (by omega), Nat.zero_testBit])
          (fun z ↦ setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)
          (fun z hz ↦ setRegN_lt hz hazd)
          (fun z ↦ by
            rw [a0 z]; exact mul_adm0 LY _)
          (fun z ↦ by
            rw [a0 z]; rfl)
          (fun z ↦ by
            rw [a1 z]; exact mul_adm1 LY _)
          (fun z ↦ by
            rw [a1 z]; exact mul_final LY _) g')
    · exact block_of_not_req sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12) dim c _
        mulx_binders (fun g' hr ↦ hG (mulx_geom (F + 8) _ (hc.amp g') harrT harr hr))
  exact hB

/-- the `cxMultiplication` row's marginal action, read from the row alone -/
theorem mulx_rowAction (F dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mulxBinds dim wE wM W bits g L lg pb wb anz az eb ew m nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MulGeom dim W bits g L pb wb az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az)
    (C : BaseCom dim) (hrow : Block sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12) c dim C) :
    MargAction C (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE
        wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + 2 * nW * laM (wE + wM) W - cb) 0) := by
  exact margAction_of_gapBlock sMULx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 12) dim c C
    (mulPreEc "ctrlIdx" anzE) (.var "cb") mulHI (mulQEc "ctrlIdx" anzE)
    (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W)
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
    (fun z ↦ mulQN T bits pb wb az (nW * lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE wM
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
    (cb + 2 * nW * laM (wE + wM) W) mulx_binders mulx_assumes mulx_ensures (hc.get "dim" dim)
    (by omega) G.hcbd
    (fun g' _ z ↦ (mulx_values F c hc harrT G.hg g' z).1)
    (fun g' _ z ↦ (mulx_values F c hc harrT G.hg g' z).2.1)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
    (fun g' _ z ↦ (mulx_values F c hc harrT G.hg g' z).2.2)
    (fun g' ↦ mulx_req (F + 8) _ (hc.amp g') harrT harr G hTW hTab hR)
    hrow

#verify_clean mulx_geom
#verify_clean mulx_req
#verify_clean mulx_anz0
#verify_clean mulx_anz1
#verify_clean mulx_lower
#verify_clean mulx_post_value
#verify_clean mulx_values
#verify_clean mulx_parsedCall
#verify_clean mulx_rowAction

end FormalRV.Audit.CainXu2026.Multiplication
