import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.ModExpRwRow

/-!
# Parsed call and row action of `gModExpIdealLoaded` with runways

This module states the `requires` of the runway `gModExpIdealLoaded` over values (`REGeom`),
converts between the parsed `requires` and the geometry, entry bounds and packed table laws
(`re_reqGeom`, `re_req`), and proves the parsed call and its row from the multiplications' rows
(`re_parsedCall`). The row's marginal action is read from the row alone (`re_rowAction`).
-/

set_option autoImplicit false

/-! ## `gModExpIdealLoaded` with runways: requires, parsed call, row action -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.GidneyEkera2021.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-- the requires, as stated, over the values -/
structure REGeom (dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize : Nat) : Prop where
  hnM : 0 < nM
  hnW : 0 < nW
  hwE : 0 < wE
  hwM : 0 < wM
  hnWc : nW = (Shared.Runway.vwWidthN ((bits + g - 1) / g) g L + wM - 1) / wM
  hpw : pb + (bits + g - 1) / g * (L + 1) ≤ wb
  hwo : wb + (bits + g - 1) / g * (L + 1) ≤ ob
  hoz : ob + (bits + g - 1) / g * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ xw
  hxc : xw + nM * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + nM * (2 * nW * laM (wE + wM) W) ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hgL : g < L
  hL2 : L < 2 * g
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)
  hts : tSize = 2 ^ (wE + wM)

section RECall

variable {dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize : Nat}

/-- multiplication `m`'s requires, at its record base -/
theorem re_mulGeom (G : REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize) {m : Nat}
    (hm : m < nM) :
    RMGeom dim W bits g L pb wb ob az xw m nW wE wM ctrl (cb + m * (2 * nW * laM (wE + wM) W)) := by
  have hkw : (m + 1) * wE ≤ nM * wE := Nat.mul_le_mul_right wE hm
  have hkM : (m + 1) * (2 * nW * laM (wE + wM) W) ≤ nM * (2 * nW * laM (wE + wM) W) :=
    Nat.mul_le_mul_right _ hm
  have e1 : (m + 1) * wE = m * wE + wE := Nat.succ_mul m wE
  have e2 : (m + 1) * (2 * nW * laM (wE + wM) W) =
      m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W := Nat.succ_mul _ _
  have := G.hxc
  have := G.hcc
  have := G.hcbd
  exact ⟨G.hnW, G.hwM, G.hwE, G.hnWc, G.hpw, G.hwo, G.hoz, G.hze, by omega, G.hcd, by omega,
    by omega, G.hb, G.hg, G.hgL, G.hL2, G.hW, G.hWP⟩

theorem re_lay (G : REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize) :
    RELay dim W ((bits + g - 1) / g) L pb wb ob az xw nM nW wE wM ctrl cb :=
  ⟨G.hwE, G.hwM, Nat.div_pos (by have := G.hb; omega) G.hg, G.hpw, G.hwo, G.hoz, G.hze, G.hxc,
    G.hcc, G.hcbd⟩

end RECall

/-- the requires, decoded -/
theorem re_reqGeom (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat} {T tb : Nat → Nat}
    (hc : Binds c (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds newDefs (F + 8) c rwME.requires) :
    REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7o, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h14
  have hb := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h13
  have hwM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h4
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 5) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 5) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hcd := ceilDiv_value newDefs new_ceilDiv_lookup (F + 7) c _ _ _ wM
    (vwWidth_value (F + 3) c _ _ _ bits g L hb hg (v _ _ _ (hc.get "bits" bits) _)
      (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) hwM
  have hNZ : SExpr.evalF newDefs (F + 8) c lwZsE = ((lwS wE wM : Nat) : ℂ) := by
    exact zs_value (F + 5) c _ _ wE wM (valN_var _ _ _ _ _ (hc.get "wExp" wE))
      (valN_var _ _ _ _ _ (hc.get "wMul" wM))
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "numMults" nM) _) h1,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) h2,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h3, hwM,
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) h7o,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _) hNZ)
      (v _ _ _ (hc.get "expWire" xw) _) h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "expWire" xw) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "numMults" nM) _)
      (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _) h9,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) h10,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h11,
    le_of_holds _ _ _ _ _ _ _ (reHI_value (F + 2) c hc) (v _ _ _ (hc.get "dim" dim) _) h12, hb,
    hg,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) h15,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) h16,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h17,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_me hc) hg)) h18,
    eq_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "tSize" tSize) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hc.get "wExp" wE)
        (hc.get "wMul" wM) _ _)) h19⟩, ?_, ?_⟩
  · intro m hm p hp k hk a ha
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    have e20 := h20 m (by rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)]; exact hm) p
      (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
      (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 8)
        (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e20 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8)
        ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a"
          (a : ℂ)) (.idx "T" (maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx
  · intro m hm p hp k hk
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact tbar_decode (F + 4)
      (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide))
      (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr
      ((h21 m (by rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)]; exact hm) p
          (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
          (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)))

/-- the requires, from the geometry, the entry bounds and the packed table laws -/
theorem re_req (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat} {T tb : Nat → Nat}
    (hc : Binds c (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize)
    (hTW : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb) :
    SProp'.holds newDefs (F + 8) c rwME.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 5) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 5) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have hcd := ceilDiv_value newDefs new_ceilDiv_lookup (F + 7) c _ _ _ wM
    (vwWidth_value (F + 3) c _ _ _ bits g L G.hb G.hg (v _ _ _ (hc.get "bits" bits) _)
      (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _))
    (v _ _ _ (hc.get "wMul" wM) _) G.hwM
  have hNZ : SExpr.evalF newDefs (F + 8) c lwZsE = ((lwS wE wM : Nat) : ℂ) := by
    exact zs_value (F + 5) c _ _ wE wM (valN_var _ _ _ _ _ (hc.get "wExp" wE))
      (valN_var _ _ _ _ _ (hc.get "wMul" wM))
  have hnv := v _ _ _ (hc.get "numWinMul" nW)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "numMults" nM) _) G.hnM,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) G.hnW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    holds_eq _ _ _ _ _ _ _ (hnv _) hcd G.hnWc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) G.hpw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) G.hwo,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) G.hoz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _) hNZ)
      (v _ _ _ (hc.get "expWire" xw) _) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "expWire" xw) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "numMults" nM) _)
      (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _) G.hxc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) G.hcc,
    holds_le _ _ _ _ _ _ _ (reHI_value (F + 2) c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hgL,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) G.hL2,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_me hc) G.hg)) G.hWP,
    holds_eq _ _ _ _ _ _ _ (v _ _ _ (hc.get "tSize" tSize) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hc.get "wExp" wE)
        (hc.get "wMul" wM) _ _)) G.hts, ?_, ?_⟩
  · intro m hm p hp k hk a ha
    rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)] at hm
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 8)
        (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8)
        ((((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a"
          (a : ℂ)) (.idx "T" (maOE.add (.var "a"))) =
          ((T (((2 * m + p) * nW + k) * tSize + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := p) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _))
        (hTW m hm p hp k hk a ha)⟩
  · intro m hm p hp k hk
    rw [valN_toN (v _ _ _ (hc.get "numMults" nM) _)] at hm
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp := (hc.push "m" m (by simp)).push "pass" p (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact (tbar_encode (F + 4)
      (((c.withVar "m" (m : ℂ)).withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide))
      (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr (hTab m hm p hp k hk))

/-- **`gModExpIdealLoaded` with runways, the parsed call and its row**, from its
multiplications' rows. -/
theorem re_parsedCall (F G dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6 * (wE + wM) + 42) eenv
        (Circ.call "gModExpIdealLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit xw, GExpr.lit nM,
            GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb,
            GExpr.lit nA] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwME newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) c dim C := by
  have bk : ∀ s, Binds (bindCtx c (rmBinds dim wE wM W bits g L pb wb ob az xw s s nWin nW tSize
      ctrl (cb + s * (2 * nW * laM (wE + wM) W)))) (rmBinds dim wE wM W bits g L pb wb ob az xw s s
        nWin nW tSize ctrl (cb + s * (2 * nW * laM (wE + wM) W))) := fun s ↦ by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun s ↦ rm_parsedCall F G dim wE wM W bits g L pb wb ob az xw s s nWin nW tSize
    ctrl (cb + s * (2 * nW * laM (wE + wM) W)) T tb _ (bk s) aenv hT htb harrT harr
    (("m", s) :: eenv) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range nM).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (G + 6 * (wE + wM) + 42) eenv
        (Circ.call "gModExpIdealLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit xw, GExpr.lit nM,
            GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize, GExpr.lit ctrl, GExpr.lit cb,
            GExpr.lit nA] MapExpr.idM) =
        unrollAsc (fun s ↦ elabAt geGadgets aenv (G + 6 * (wE + wM) + 40) (("m", 0 + s) :: eenv)
          (Circ.call "gMultiplicationRwLoaded"
            [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
              GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit xw,
              GExpr.lit (0 + s),
              GExpr.lit (0 + s), GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize, GExpr.lit ctrl,
              GExpr.lit (cb + (0 + s) * (2 * nW * maStrN wE wM W))] MapExpr.idM)) (nM - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro s
    simp only [Nat.zero_add, maStr_eq]
    exact hlow s
  have hx := fun g' z ↦ hc.word (by simp) g' z
  by_cases hG : REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ m, m < nM → ∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb)
  · obtain ⟨G0, hTW, hTab⟩ := hG
    have LY := re_lay G0
    have mk : ∀ m, m < nM → MargAction (Cm m)
        (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl
          (cb + m * (2 * nW * laM (wE + wM) W)) (2 * nW * laM (wE + wM) W))
        (restWires dim (gapWires dim (cb + m * (2 * nW * laM (wE + wM) W))
          (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W)))
        (fun x ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl
          (xw + m * wE) m nW tSize wE wM x) (cb + m * (2 * nW * laM (wE + wM) W))
          (cb + m * (2 * nW * laM (wE + wM) W) + 2 * nW * laM (wE + wM) W -
            (cb + m * (2 * nW * laM (wE + wM) W))) 0) := fun m hm ↦
      rm_rowAction F dim wE wM W bits g L pb wb ob az xw m m nWin nW tSize ctrl
        (cb + m * (2 * nW * laM (wE + wM) W)) T _ (bk m) harrT (re_mulGeom G0 hm)
        (fun g' ↦ rm_req (F + 3 * ((bits + g - 1) / g - 1) + 6) _ ((bk m).amp g') harrT harr
          (re_mulGeom G0 hm) (fun p hp k hk a ha ↦ hTW m hm p hp k hk a ha)
          (fun p hp k hk ↦ hTab m hm p hp k hk))
        (Cm m) (hrow m)
    exact block_of_gapState rwME newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) dim c _
      rePreE (.var "cb") meHI reQE
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (nM * (2 * nW * laM (wE + wM) W)))
      (reQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW tSize) cb
      (cb + nM * (2 * nW * laM (wE + wM) W))
      re_binders re_assumes re_ensures (hc.get "dim" dim) (by omega) G0.hcbd
      (fun g' _ z ↦ rePreE_value (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 8) _ (hx g' z)
        (wordVar c g' z) G0.hg)
      (fun g' _ z ↦ reQE_value F _ (hx g' z) harrT (wordVar c g' z) G0.hb G0.hg
        (le_of_lt G0.hgL))
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
      (fun g' _ z ↦ reHI_value (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 10) _ (hx g' z))
      (fun g' _ ↦ re_chain LY Cm mk g')
  · exact block_of_not_req rwME newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) dim c _
      re_binders
      (fun g' hr ↦ hG (re_reqGeom (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 8) _ (hc.amp g')
        harrT harr hr))

/-- the runway `gModExpIdealLoaded` row's marginal action, read from the row alone -/
theorem re_rowAction (F dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA : Nat)
    (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (meBinds dim wE wM W bits g L pb wb ob az xw nM nWin nW tSize ctrl cb nA))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : REGeom dim W bits g L pb wb ob az xw nM nW wE wM ctrl cb tSize)
    (hreq : ∀ g', SProp'.holds newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16)
      (ampCtx c g') rwME.requires)
    (C : BaseCom dim)
    (hrow : Block rwME newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) c dim C) :
    MargAction C
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (nM * (2 * nW * laM (wE + wM) W)))
      (restWires dim (gapWires dim cb (cb + nM * (2 * nW * laM (wE + wM) W))))
      (fun z ↦ setRegN (reQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl xw nM wE
        wM nW tSize z) cb (cb + nM * (2 * nW * laM (wE + wM) W) - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  exact margAction_of_gapBlock rwME newDefs (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 16) dim c
    C rePreE (.var "cb") meHI reQE
    (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
      (nM * (2 * nW * laM (wE + wM) W)))
    (reQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl xw nM wE wM nW tSize) cb
    (cb + nM * (2 * nW * laM (wE + wM) W))
    re_binders re_assumes re_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ rePreE_value (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 8) _ (hx g' z)
      (wordVar c g' z) G.hg)
    (fun g' _ z ↦ reQE_value F _ (hx g' z) harrT (wordVar c g' z) G.hb G.hg (le_of_lt G.hgL))
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ reHI_value (F + 3 * ((bits + g - 1) / g - 1) + 2 * nM + 10) _ (hx g' z))
    hreq hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.re_parsedCall
