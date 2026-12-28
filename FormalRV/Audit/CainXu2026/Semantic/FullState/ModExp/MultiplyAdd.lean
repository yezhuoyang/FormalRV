import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.LookupAddLoaded
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MultiplyAddRow

/-!
# Cain–Xu `cxMultiplyAdd`: one pass of windowed lookup-adds

This module proves the full-state row of `cxMultiplyAdd`, one pass whose windows' lookup-adds run in
sequence, from its windows' rows only. It states the spec with the layout facts `MaFacts`, decodes
and encodes the `requires` (`max_geom`, `max_req`), carries the clear band through the pass
(`max_anz`), lowers the call (`max_lower`, with the record stride `cxStrN`), checks the define
tables, and evaluates the one-piece pass sum (`pass_sum_lookup`, `pass_sum_value`,
`max_post_value`). The row is `max_parsedCall`, and `max_rowAction` is its marginal action.
`Multiplication` builds on it.
-/

set_option autoImplicit false

/-! ## `cxMultiplyAdd`: one pass, its windows' lookup-adds in sequence

GE2021's `gMultiplyAddRwLoaded` with the runway adder's ancilla band clear on every word. Its
row is GE2021's `ma_chainV` at the precomposition `v = clear anzBase`, each window entering
through `lwx_rowAction`. -/

namespace FormalRV.Audit.CainXu2026.MultiplyAdd

open FormalRV.Audit.CainXu2026 FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.SharedGadgets
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam (elabAt)
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.SharedGadgets.FullState (MAGeom MALay LWGeom ma_lay ma_lwGeom ma_P lwS laM
  maPreN maQN maClrN maStN maInp maOut maPreEc maQEc maHI maBindsC maW_value ma_chainV ma_adm
  ma_step ma_fI ma_fO maO_value maO_reads offBinds UNLTable readsAt_add bandFrame_setRegN BandFrame)
open FormalRV.Audit.GidneyEkera2021.FullState (maPreEc_valueD maHI_valueCD maNZ_valueD tbar_decode
  tbar_encode)
open FormalRV.Audit.SharedGadgets.FullState.BandFrame (comp)
open FormalRV.Audit.CainXu2026.CxFullLeaves
  (new_regWidth_lookup new_pieceCount_lookup new_ceilDiv_lookup)
open FormalRV.Audit.CainXu2026.CxFullLeaves (fuel_cast)
open FormalRV.Audit.CainXu2026.LookupAdd (anzE anzBinds anzE_value DecFit)
open FormalRV.Audit.CainXu2026.LookupAddLoaded (lwxBinds LwFacts lwxDefs lwx_agree lwx_closed
  cx_lwBuild)
open FormalRV.Audit.SharedGadgets.HoareLoadedStateValue (passSumN)
open FormalRV.Audit.GidneyEkera2021.FullState (maClrEc_valueD maTg_valueC maSr_valueC
  new_getReg_lookup new_setReg_lookup)
open FormalRV.Audit.SharedGadgets.FullState (maSrE maTgE maClrEc maNZE maNRE lwWE)
open Matrix

/-! ### The spec -/

qparmspec_def sMAx from
  "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "cxMultiplyAdd"

theorem max_binders : sMAx.binders = [("α", none)] := rfl
theorem max_assumes : sMAx.assumes = some { ket := fullKet (maPreEc "ctrlIdx" anzE) } := rfl
theorem max_ensures : sMAx.ensures = some { ket := gapKet (.var "cb") maHI (maQEc "ctrlIdx" anzE) }
  := rfl

abbrev maxBinds (dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb : Nat) :
    List (String × Nat) :=
  [("dim", dim), ("wExp", wE), ("wMul", wM), ("W", W), ("bits", bits), ("gSep", g),
    ("pieceLen", L), ("lg", lg), ("pBase", pb), ("wBase", wb), ("anzBase", anz),
    ("addrZone", az), ("eBase", eb), ("eWin", ew), ("m", m), ("pass", pass), ("numWinMul", nW),
    ("tSize", tSize), ("ctrlIdx", ctrl), ("cb", cb)]

/-- the adder's own layout facts at this level, and the decoded lookup's: its copies of the
`wExp + wMul` address bits fit the register band (`DecFit`) -/
def MaFacts (wE wM bits g L lg wb anz az : Nat) : Prop :=
  2 < L ∧ 2 ^ lg ≤ L ∧ L < 2 * 2 ^ lg ∧
    wb + (bits + g - 1) / g * (2 * L + 1) ≤ anz ∧ anz + (bits + g - 1) / g * (2 * L + 1) ≤ az ∧
    DecFit (wE + wM) bits g L

/-! ### The requires, decoded and encoded -/

section Req

variable {dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb : Nat}

theorem max_geom (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sMAx.requires) :
    MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb ∧
      (∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) → T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
          T tb) ∧
      MaFacts wE wM bits g L lg wb anz az := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hfit, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (maBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl
    cb) := hc.mono (by simp)
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h16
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
  have h8' := le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _)
    hrw) (v _ _ _ (hc.get "anzBase" anz) _) h8
  have h9' := le_of_holds _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _)
    hrw) (v _ _ _ (hc.get "addrZone" az) _) h9
  have hL2 := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vL h17
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) h1, hwM,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h3,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "pass" pass) _) (evalF_lit_any _ _ _ _) h4,
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (hnv _) (v _ _ _ (hc.get "wMul" wM) _))
      hrw h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h7,
    by omega,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _)
      (maNZ_valueD _ cx_lwBuild (F + 1) c (hc.get "numWinMul" nW)
      (hc.get "wExp" wE) (hc.get "wMul" wM))) (v _ _ _ (hc.get "eBase" eb) _) h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _)))
      (v _ _ _ (hc.get "ctrlIdx" ctrl) _) h11,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      h12,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrlIdx" ctrl) _) (v _ _ _ (hc.get "cb" cb) _)
      h13,
    le_of_holds _ _ _ _ _ _ _ (maHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) h14,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h15, hg,
    by omega, le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) vL h18,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h21,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (pieceCount_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs new_pieceCount_lookup
        new_ceilDiv_lookup
          (F + 2) c _ _ bits g (v _ _ _ (hc.get "bits" bits) _) (v _ _ _ (hc.get "gSep" g) _)
          hg)) h22,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "bits" bits) _) h23,
    eq_of_holds _ _ _ _ _ _ _ vL (v _ _ _ (hc.get "bits" bits) _) h24⟩, ?_, ?_,
    hL2, le_of_holds _ _ _ _ _ _ _ vp vL h19,
    lt_of_holds _ _ _ _ _ _ _ vL (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) vp) h20,
      h8', h9',
    le_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "wExp" wE) _) (v _ _ _ (hc.get "wMul" wM) _)) (evalF_lit_any _ _ _ _)))
      (evalF_lit_any _ _ _ _) Nat.one_le_two_pow) hrw hfit⟩
  · intro k hk a ha
    have hck := hc.bind "k" (by simp) (k : ℂ)
    have e25 := h25 k (by rw [valN_toN (hnv _)]; exact hk)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
      (c.withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e25 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        ((c.withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + pass) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := pass) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx
  · intro k hk
    have hck := hc.bind "k" (by simp) (k : ℂ)
    exact tbar_decode F (c.withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := pass) (nW := nW) (tSize := tSize) c
        (hc.mono (by simp)) k) harrT harr
      ((LookupAdd.cx_pfHolds (F + 4) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
        FormalRV.Audit.SharedGadgets.FullState.tbarLaw, FormalRV.Audit.SharedGadgets.FullState.maOE,
        FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mpr
        (h26 k (by rw [valN_toN (hnv _)]; exact hk)))

theorem max_req (F : Nat) (c : Ctx) {T tb : Nat → Nat}
    (hc : Binds c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb)
    (hTW : ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az) :
    SProp'.holds FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4) c sMAx.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu c' s x hs
  have hs : Binds c (maBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl
    cb) := hc.mono (by simp)
  obtain ⟨hL2, hlo, hhi, h8', h9', hfit⟩ := hR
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
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "pass" pass) _) (evalF_lit_any _ _ _ _) G.hpass,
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
      (v _ _ _ (hc.get "anzBase" anz) _) h8',
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "anzBase" anz) _) hrw)
      (v _ _ _ (hc.get "addrZone" az) _) h9',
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
    holds_le _ _ _ _ _ _ _ (maHI_valueCD _ cx_lwBuild F c hs) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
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
  · intro k hk a ha
    rw [valN_toN (hnv _)] at hk
    have hck := hc.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
      (c.withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 4)
        ((c.withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (FormalRV.Audit.SharedGadgets.FullState.maOE.add (.var "a"))) =
          ((T (((2 * m + pass) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := pass) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _))
        (hTW k hk a ha)⟩
  · intro k hk
    rw [valN_toN (hnv _)] at hk
    have hck := hc.bind "k" (by simp) (k : ℂ)
    exact (LookupAdd.cx_pfHolds (F + 4) _ _ (by simp [SProp'.appsOf, SExpr.appsOf,
      FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).mp
      (tbar_encode F (c.withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := pass) (nW := nW) (tSize := tSize) c
        (hc.mono (by simp)) k) harrT harr (hTab k hk))

end Req

/-! ### The clear band through the pass -/

/-- the word before each window leaves the runway adder's band clear -/
theorem max_anz {dim W bits g L pb wb az eb ew nW wE wM ctrl cb m pass tSize anz : Nat}
    {T : Nat → Nat} (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb)
    (h8 : wb + (bits + g - 1) / g * (2 * L + 1) ≤ anz)
    (h9 : anz + (bits + g - 1) / g * (2 * L + 1) ≤ az) (k z : Nat) :
    setRegN (maStN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) anz
        ((bits + g - 1) / g * (2 * L + 1)) 0 =
      maStN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (eb + ew * wE) m pass nW tSize wE wM k
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) := by
  have hR := FormalRV.Audit.SharedGadgets.FullState.ma_R G
  have hpw := G.hpw
  have hze := G.hze
  have hec := G.hec
  have hcc := G.hcc
  have htg : pb + ((m + pass + 1) % 2) * (wb - pb) ≤ wb := by
    rcases Nat.mod_two_eq_zero_or_one (m + pass + 1) with h | h <;> rw [h] <;> omega
  generalize pb + ((m + pass + 1) % 2) * (wb - pb) = tg at htg ⊢
  apply setRegN_zero_self
  intro S hS
  simp (disch := omega) only [maStN, maPreN, maClrN, testBit_setRegN_out, testBit_setRegN_in,
    Nat.zero_testBit]

/-! ### The lowering -/

/-- the record stride as CainXu's source writes it -/
def cxStrN (wE wM W : Nat) : Nat :=
  2 ^ (wE + wM) - 1 + W + 2 ^ ((wE + wM) / 2) - (wE + wM) / 2 - 1 +
    2 ^ (wE + wM - (wE + wM) / 2) - (wE + wM - (wE + wM) / 2) - 1

theorem cxStr_eq (wE wM W : Nat) : cxStrN wE wM W = laM (wE + wM) W := by
  have h1 := Nat.lt_two_pow_self (n := (wE + wM) / 2)
  have h2 := Nat.lt_two_pow_self (n := wE + wM - (wE + wM) / 2)
  have h3 := Nat.one_le_two_pow (n := wE + wM)
  unfold cxStrN laM FormalRV.Audit.SharedGadgets.FullState.pprM
  omega

theorem max_lower (dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb G : Nat)
    (aenv : ArrEnv) (env venv : VarEnv) (Cm : Nat → BaseCom dim)
    (hC : ∀ s, (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 37) (("k", 0 + s) :: env)
      (Circ.call "cxLaAt"
        [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
          GExpr.lit lg, GExpr.lit (pb + ((m + pass) % 2) * (wb - pb)),
          GExpr.lit (pb + ((m + pass + 1) % 2) * (wb - pb)), GExpr.lit anz, GExpr.lit az,
          GExpr.lit eb, GExpr.lit ew, GExpr.lit (0 + s), GExpr.lit ctrl,
          GExpr.lit (((2 * m + pass) * nW + (0 + s)) * tSize),
          GExpr.lit (cb + (0 + s) * cxStrN wE wM W)] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (Cm s)) :
    (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env
      (Circ.call "cxMultiplyAdd"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit eb, .lit ew, .lit m, .lit pass, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some ((List.range nW).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip) := by
  have he : elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) env
      (Circ.call "cxMultiplyAdd"
        [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb, .lit anz,
          .lit az, .lit eb, .lit ew, .lit m, .lit pass, .lit nW, .lit tSize, .lit ctrl, .lit cb]
        MapExpr.idM) =
      FormalRV.QParam.unrollAsc (fun s ↦ elabAt cxGadgets aenv (G + 6 * (wE + wM) + 37)
        (("k", 0 + s) :: env) (Circ.call "cxLaAt"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit lg, GExpr.lit (pb + ((m + pass) % 2) * (wb - pb)),
            GExpr.lit (pb + ((m + pass + 1) % 2) * (wb - pb)), GExpr.lit anz, GExpr.lit az,
            GExpr.lit eb, GExpr.lit ew, GExpr.lit (0 + s), GExpr.lit ctrl,
            GExpr.lit (((2 * m + pass) * nW + (0 + s)) * tSize),
            GExpr.lit (cb + (0 + s) * cxStrN wE wM W)] MapExpr.idM)) (nW - 0) := rfl
  rw [he, Nat.sub_zero]
  exact toBaseCom_unrollAsc aenv dim venv 0 _ Cm hC nW

/-! ### The define tables

The row is proved at CainXu's own table `cxNewDefs`, whose `regWidth` is its own. The words'
other defines are GE2021's (`lwxDefs`), so GE2021's value lemmas carry over: the closed words
through `lwx_agree`, the words over the machine word through their table-general forms. The post
word also reads CainXu's one-piece `gePassSum`, evaluated below. -/

theorem toCx {f : Nat} {c : Ctx} {e : SExpr} {v : ℂ} (he : CallsWithin lwxDefs e)
    (h : SExpr.evalF FormalRV.Audit.GidneyEkera2021.FullState.newDefs f c e = v) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs f c e = v :=
  (evalF_defEnv_congr _ _ lwxDefs lwx_agree lwx_closed f e he c) ▸ h

theorem cx_setReg_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p => p.1 == "setReg") =
    FormalRV.Audit.GidneyEkera2021.FullState.newDefs.find? (fun p => p.1 == "setReg") :=
  (lwx_agree "setReg" (by simp [lwxDefs, FormalRV.Audit.CainXu2026.LookupAdd.laxDefs,
    FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).symm

theorem cx_getReg_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p => p.1 == "getReg") =
    FormalRV.Audit.GidneyEkera2021.FullState.newDefs.find? (fun p => p.1 == "getReg") :=
  (lwx_agree "getReg" (by simp [lwxDefs, FormalRV.Audit.CainXu2026.LookupAdd.laxDefs,
    FormalRV.Audit.CainXu2026.CxFixup.pfDefs])).symm

/-! ### CainXu's one-piece pass sum -/

private def passIndex : SExpr :=
  .add (.add (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
      (.var "numWinMul")) (.var "k")) (.var "tSize")) (.var "e"))
    (.mul (.pow (.lit 2) (.var "wExp"))
      (.mod (.shr (.var "y") (.mul (.var "k") (.var "wMul")))
        (.pow (.lit 2) (.var "wMul"))))

private def passBody : SExpr := .sum "k" (.var "numWinMul") (.idx "T" passIndex)

/-- CainXu's source keeps the one-piece addend sum, with this argument order. -/
theorem pass_sum_lookup :
    FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs.find? (fun p ↦ p.1 == "gePassSum") =
    some ("gePassSum",
      { params := ["wExp", "wMul", "y", "e", "m", "pass", "numWinMul", "tSize"]
        body := passBody }) := rfl

/-- The addend sum needs one application level, whatever its number of windows. -/
theorem pass_sum_value (F : Nat) (c : Ctx) (WE WM Y E M P C S : SExpr)
    (we wm y e m pass count ts : Nat) (T : Nat → Nat)
    (hwe : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c WE = (we : ℂ))
    (hwm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c WM = (wm : ℂ))
    (hy : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c Y = (y : ℂ))
    (he : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c E = (e : ℂ))
    (hm : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c M = (m : ℂ))
    (hp : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c P = (pass : ℂ))
    (hc : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c C = (count : ℂ))
    (hs : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c S = (ts : ℂ))
    (hT : ∀ a, c.lookupArr "T" a = (T a : ℂ)) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 1) c
    (.app "gePassSum" [WE, WM, Y, E, M, P, C, S]) = (passSumN we wm y e m pass count ts T : ℂ) := by
  have hunfold : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 1) c
      (.app "gePassSum" [WE, WM, Y, E, M, P, C, S]) =
      SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F { c with vars :=
        [("wExp", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c WE),
          ("wMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c WM),
          ("y", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c Y),
          ("e", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c E),
          ("m", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c M),
          ("pass", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c P),
          ("numWinMul", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c C),
          ("tSize", SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c S)] ++ c.vars }
            passBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [pass_sum_lookup]
    rfl
  rw [hunfold, hwe, hwm, hy, he, hm, hp, hc, hs]
  let c' : Ctx := { c with vars := [("wExp", (we : ℂ)), ("wMul", (wm : ℂ)),
    ("y", (y : ℂ)), ("e", (e : ℂ)), ("m", (m : ℂ)), ("pass", (pass : ℂ)),
    ("numWinMul", (count : ℂ)), ("tSize", (ts : ℂ))] ++ c.vars }
  change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c' passBody = _
  unfold passBody passSumN
  rw [valN_sum FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F c' "k" (.var "numWinMul")
    (.idx "T" passIndex) count (fun k ↦ T (((2 * m + pass) * count + k) * ts + e +
      2 ^ we * ((y >>> (k * wm)) % 2 ^ wm)))
    (valN_var _ _ _ _ _ (by simp [c', Ctx.lookupVar])) ?_, foldl_range_add_eq_sum]
  intro k _
  let ck := c'.withVar "k" (k : ℂ)
  change SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F ck (.idx "T" passIndex) = _
  have hv (s : String) (n : Nat) (h : ck.lookupVar s = (n : ℂ)) :=
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F ck s n h
  have hidx : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F ck passIndex =
      ((((2 * m + pass) * count + k) * ts + e +
        2 ^ we * ((y >>> (k * wm)) % 2 ^ wm) : Nat) : ℂ) := by
    apply evalF_add_nat
    · apply evalF_add_nat
      · apply evalF_mul_nat
        · apply evalF_add_nat
          · apply evalF_mul_nat
            · apply evalF_add_nat
              · exact evalF_mul_nat _ _ _ _ _ 2 m (evalF_lit_any _ _ _ _)
                  (hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar]))
              · exact hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar])
            · exact hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar])
          · exact hv _ _ (by simp [ck, Ctx.withVar, Ctx.lookupVar])
        · exact hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar])
      · exact hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar])
    · apply evalF_mul_nat
      · exact valN_pow _ _ _ _ _ 2 we (evalF_lit_any _ _ _ _)
          (hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar]))
      · apply valN_mod
        · simpa only [Nat.shiftRight_eq_div_pow] using
            valN_shr FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs F ck (.var "y")
            (.mul (.var "k") (.var "wMul")) y
              (k * wm) (hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar]))
              (evalF_mul_nat _ _ _ _ _ k wm
                (hv _ _ (by simp [ck, Ctx.withVar, Ctx.lookupVar]))
                (hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar])))
        · exact valN_pow _ _ _ _ _ 2 wm (evalF_lit_any _ _ _ _)
            (hv _ _ (by simp [ck, c', Ctx.withVar, Ctx.lookupVar]))
        · exact Nat.two_pow_pos _
  rw [evalF_idx_any, valN_toN hidx]
  exact hT _

/-- the post word at CainXu's table: the target gains the pass sum of its windows -/
theorem max_post_value (F : Nat) (cc : Ctx)
    {dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb z : Nat} {T : Nat → Nat}
    (h : Binds cc (maBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl
      cb))
    (harrT : ∀ j, cc.lookupArr "T" j = ((T j : Nat) : ℂ))
    (hZ : ∀ fu, F ≤ fu → SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc anzE =
    (z : ℂ)) (hpw : pb ≤ wb) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 7) cc (maQEc "ctrlIdx" anzE) =
      (maQN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW
        tSize wE wM z : ℂ) := by
  have vc := fun (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs fu cc s x hs
  have hgr := cx_getReg_lookup.trans new_getReg_lookup
  have hsrc := getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (F + 4) cc _ _ _
    z _ bits (hZ _ (by omega)) (toCx (by simp [CallsWithin, SExpr.appsOf, maSrE])
      (maSr_valueC _ cc h hpw)) (vc _ _ (h.get "bits" bits) _)
  have hexp := getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (F + 4) cc _ _ _ z
    (eb + ew * wE) wE (hZ _ (by omega))
    (aff_value _ _ _ _ _ _ eb ew wE (h.get "eBase" eb) (h.get "eWin" ew) (h.get "wExp" wE))
    (vc _ _ (h.get "wExp" wE) _)
  have htg := getReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs hgr (F + 5) cc _ _ _
    z _ bits (hZ _ (by omega)) (toCx (by simp [CallsWithin, SExpr.appsOf, maTgE])
      (maTg_valueC _ cc h hpw)) (vc _ _ (h.get "bits" bits) _)
  have hg := pass_sum_value (F + 5) cc _ _ _ _ _ _ _ _ wE wM
    (getRegN z (pb + ((m + pass) % 2) * (wb - pb)) bits) (getRegN z (eb + ew * wE) wE) m pass nW
    tSize T (vc _ _ (h.get "wExp" wE) _) (vc _ _ (h.get "wMul" wM) _) hsrc hexp
    (vc _ _ (h.get "m" m) _) (vc _ _ (h.get "pass" pass) _) (vc _ _ (h.get "numWinMul" nW) _)
    (vc _ _ (h.get "tSize" tSize) _) harrT
  have hclr : SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 6) cc
    (maClrEc "ctrlIdx" anzE) = (maClrN bits pb wb az (nW * lwS wE wM) ctrl z : ℂ) :=
    maClrEc_valueD _ cx_lwBuild F cc (h.mono (by simp)) hZ
  exact setReg_value FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (cx_setReg_lookup.trans new_setReg_lookup) (F + 6) cc _ _ _ _ _ _ bits _ hclr
    (toCx (by simp [CallsWithin, SExpr.appsOf, maTgE]) (maTg_valueC _ cc h hpw))
    (vc _ _ (h.get "bits" bits) _)
    (valN_mod _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ htg hg)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vc _ _ (h.get "bits" bits) _))
      (Nat.two_pow_pos _))

/-! ### The parsed call and its row -/

theorem max_values (F : Nat) (c : Ctx)
    {dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb : Nat} {T : Nat → Nat}
    (hc : Binds c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (hg : 0 < g) (hpw : pb ≤ wb)
    (a : Nat → ℂ) (z : Nat) :
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) (maPreEc "ctrlIdx" anzE) =
      (maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) (maQEc "ctrlIdx" anzE) =
      (maQN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW
        tSize wE wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0) : ℂ) ∧
    SExpr.evalF FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11)
    ((ampCtx c a).withVar "z" (z : ℂ)) maHI = ((cb + nW * laM (wE + wM) W : Nat) : ℂ) := by
  have hx := hc.word (by simp) a z
  have hs : Binds ((ampCtx c a).withVar "z" (z : ℂ))
      (maBindsC "ctrlIdx" dim wE wM W bits g L pb wb az eb ew m pass nW tSize ctrl cb) :=
    hx.mono (by simp)
  have hZ := anzE_value (bits := bits) (g := g) (L := L) (anz := anz) F _ (hx.mono (by simp))
    (wordVar c a z) hg
  exact ⟨fuel_cast (maPreEc_valueD _ cx_lwBuild (F + 4) _ hs hZ) (by omega),
    fuel_cast (max_post_value (F + 4) _ hs harrT hZ hpw) (by omega),
    fuel_cast (maHI_valueCD _ cx_lwBuild (F + 7) _ hs) (by omega)⟩

/-- **`cxMultiplyAdd`, the parsed call and its row**, from its windows' rows only. -/
theorem max_parsedCall
    (F G dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (G + 6 * (wE + wM) + 39) eenv
        (Circ.call "cxMultiplyAdd"
          [.lit wE, .lit wM, .lit W, .lit bits, .lit g, .lit L, .lit lg, .lit pb, .lit wb,
            .lit anz, .lit az, .lit eb, .lit ew, .lit m, .lit pass, .lit nW, .lit tSize, .lit ctrl,
            .lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) c dim C := by
  have bk : ∀ s, Binds (bindCtx c (lwxBinds dim wE wM W bits g L lg
      (pb + ((m + pass) % 2) * (wb - pb)) (pb + ((m + pass + 1) % 2) * (wb - pb)) anz az eb ew s
      ctrl (((2 * m + pass) * nW + s) * tSize) (cb + s * laM (wE + wM) W)))
      (lwxBinds dim wE wM W bits g L lg (pb + ((m + pass) % 2) * (wb - pb))
        (pb + ((m + pass + 1) % 2) * (wb - pb)) anz az eb ew s ctrl
        (((2 * m + pass) * nW + s) * tSize) (cb + s * laM (wE + wM) W)) := fun s ↦ by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun s ↦ LookupAddLoaded.lwx_parsedCall F G dim wE wM W bits g L lg
    (pb + ((m + pass) % 2) * (wb - pb)) (pb + ((m + pass + 1) % 2) * (wb - pb)) anz az eb ew s ctrl
    (((2 * m + pass) * nW + s) * tSize) (cb + s * laM (wE + wM) W) T tb _ (bk s) aenv hT htb
    harrT harr (("k", s) :: eenv) venv
  choose Cm hlow hrow using hcall
  refine ⟨_, max_lower dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb G aenv
    eenv venv Cm (fun s ↦ by rw [Nat.zero_add, cxStr_eq]; exact hlow s), ?_⟩
  have hB : Block sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) c dim
      ((List.range nW).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip) := by
    by_cases hG : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb ∧
        (∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
          T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W) ∧
        (∀ k, k < nW →
          UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2)
            (((2 * m + pass) * nW + k) * tSize) T tb) ∧
        MaFacts wE wM bits g L lg wb anz az
    · obtain ⟨G0, hTW, hTab, hL2, hlo, hhi, h8, h9, hfit⟩ := hG
      have LY := ma_lay G0 m
      have hP := ma_P G0
      have hpw : pb ≤ wb := by have := G0.hpw; omega
      have hcbd := G0.hcbd
      have hcc := G0.hcc
      have hze := G0.hze
      have hsr : pb + ((m + pass) % 2) * (wb - pb) ≤ wb := by
        rcases Nat.mod_two_eq_zero_or_one (m + pass) with h | h <;> rw [h] <;> omega
      have htg : pb + ((m + pass + 1) % 2) * (wb - pb) ≤ wb := by
        rcases Nat.mod_two_eq_zero_or_one (m + pass + 1) with h | h <;> rw [h] <;> omega
      have mk : ∀ k, k < nW → MargAction (Cm k)
          (fun z ↦ maInp bits (pb + ((m + pass + 1) % 2) * (wb - pb)) az (lwS wE wM) ctrl cb
            (laM (wE + wM) W) k (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
          (restWires dim (gapWires dim (cb + k * laM (wE + wM) W)
            (cb + k * laM (wE + wM) W + laM (wE + wM) W)))
          (fun z ↦ maOut T bits (pb + ((m + pass + 1) % 2) * (wb - pb))
            (pb + ((m + pass) % 2) * (wb - pb)) az (lwS wE wM) ctrl cb (laM (wE + wM) W) eb ew m
            pass nW tSize wE wM k (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) := by
        intro k hk
        have h := FormalRV.Audit.CainXu2026.LookupAddLoaded.lwx_rowAction F dim wE wM W bits g L lg
          (pb + ((m + pass) % 2) * (wb - pb)) (pb + ((m + pass + 1) % 2) * (wb - pb)) anz az eb
          ew k ctrl (((2 * m + pass) * nW + k) * tSize) (cb + k * laM (wE + wM) W) T tb _ (bk k)
          harrT harr (ma_lwGeom G0 m hk) (hTW k hk) (hTab k hk)
          ⟨hL2, hlo, hhi, by have := max_le hsr htg; omega, h9, hfit⟩ (Cm k) (hrow k)
        rw [hP, G0.hLb, G0.hgb] at h
        rw [hP, G0.hLb]
        exact h
      have hbf : ∀ k, k < nW → BandFrame (fun z ↦ setRegN z anz
          ((bits + g - 1) / g * (2 * L + 1)) 0) cb (cb + k * laM (wE + wM) W) := fun k _ ↦
        bandFrame_setRegN _ _ 0 cb _ (Or.inl (by have := G0.hec; omega))
      have hanz := max_anz (T := T) (m := m) (tSize := tSize) G0 h8 h9
      exact block_of_gapState sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) dim c _
        (maPreEc "ctrlIdx" anzE) (.var "cb") maHI (maQEc "ctrlIdx" anzE)
        (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
          (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
        (fun z ↦ maQN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
          (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW
          tSize wE wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + nW * laM (wE + wM) W) max_binders max_assumes max_ensures (hc.get "dim" dim)
        (by omega) hcbd
        (fun g' _ z ↦ (max_values F c hc harrT G0.hg hpw g' z).1)
        (fun g' _ z ↦ (max_values F c hc harrT G0.hg hpw g' z).2.1)
        (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
        (fun g' _ z ↦ (max_values F c hc harrT G0.hg hpw g' z).2.2)
        (fun g' _ ↦ ma_chainV LY Cm _ _ mk (fun k hk ↦ (hbf k hk).comp (ma_fI LY hk))
          (fun k hk ↦ (hbf k hk).comp (ma_fO LY hk))
          (fun k hk x _ _ w h1 h2 ↦ by
            show (setRegN _ (cb + k * laM (wE + wM) W) _ 0).testBit w = false
            rw [testBit_setRegN_in h1 (by omega), Nat.zero_testBit])
          (fun z ↦ setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)
          (fun z hz ↦ setRegN_lt hz (by have := G0.hec; have := G0.hcd; omega))
          (fun k hk z ↦ by rw [hanz k z]; exact ma_adm LY hk _)
          (fun k hk z ↦ by rw [hanz k z]; exact ma_step LY hk _) g')
    · exact block_of_not_req sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) dim c _
        max_binders (fun g' hr ↦ hG (max_geom (F + 7) _ (hc.amp g') harrT harr hr))
  exact hB

/-- the `cxMultiplyAdd` row's marginal action, read from the row alone -/
theorem max_rowAction (F dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb :
    Nat) (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (maxBinds dim wE wM W bits g L lg pb wb anz az eb ew m pass nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MAGeom dim W bits g L pb wb az eb ew pass nW wE wM ctrl cb)
    (hTW : ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
        T tb)
    (hR : MaFacts wE wM bits g L lg wb anz az)
    (C : BaseCom dim) (hrow : Block sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 11) c
    dim C) :
    MargAction C (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
        (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
      (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (maQN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
        (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW
        tSize wE wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
        (cb + nW * laM (wE + wM) W - cb) 0) := by
  have hpw : pb ≤ wb := by have := G.hpw; omega
  exact margAction_of_gapBlock sMAx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs
    (F + 11) dim c C (maPreEc "ctrlIdx" anzE) (.var "cb") maHI (maQEc "ctrlIdx" anzE)
    (fun z ↦ maPreN bits pb wb az (nW * lwS wE wM) ctrl cb (nW * laM (wE + wM) W)
      (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0))
    (fun z ↦ maQN T bits pb wb (pb + ((m + pass + 1) % 2) * (wb - pb))
      (pb + ((m + pass) % 2) * (wb - pb)) az (nW * lwS wE wM) ctrl (eb + ew * wE) m pass nW
      tSize wE wM (setRegN z anz ((bits + g - 1) / g * (2 * L + 1)) 0)) cb
    (cb + nW * laM (wE + wM) W) max_binders max_assumes max_ensures (hc.get "dim" dim)
    (by omega) G.hcbd
    (fun g' _ z ↦ (max_values F c hc harrT G.hg hpw g' z).1)
    (fun g' _ z ↦ (max_values F c hc harrT G.hg hpw g' z).2.1)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hc.word (by simp) g' z).get "cb" cb))
    (fun g' _ z ↦ (max_values F c hc harrT G.hg hpw g' z).2.2)
    (fun g' ↦ max_req (F + 7) _ (hc.amp g') harrT harr G hTW hTab hR)
    hrow

#verify_clean max_geom
#verify_clean max_req
#verify_clean max_anz
#verify_clean cxStr_eq
#verify_clean max_lower
#verify_clean max_post_value
#verify_clean max_values
#verify_clean max_parsedCall
#verify_clean max_rowAction

end FormalRV.Audit.CainXu2026.MultiplyAdd
