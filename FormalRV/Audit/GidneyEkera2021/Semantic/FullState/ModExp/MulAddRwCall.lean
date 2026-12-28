import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedCall2Rw

/-!
# The `requires` of `gMultiplyAddRwLoaded` with runways

This module states the `requires` of the runway multiply-add pass `gMultiplyAddRwLoaded` over values
(`MRGeom`) and derives what its calls need from it: the source and target registers of the pass
(`mrg_ts`), its layout (`mrg_lay`) and window `k`'s `requires` (`mrg_lr`). `mr_reqGeom` and `mr_req`
convert between the parsed `requires` and the geometry, entry bounds and packed table laws.
-/

set_option autoImplicit false

/-! ## `gMultiplyAddRwLoaded` with runways: requires, parsed call, row action -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.GidneyEkera2021.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

/-- the requires, as stated, over the values -/
structure MRGeom (dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb : Nat) : Prop where
  hnW : 0 < nW
  hwM : 0 < wM
  hwE : 0 < wE
  hpass : pass < 2
  hnWc : nW = (Shared.Runway.vwWidthN ((bits + g - 1) / g) g L + wM - 1) / wM
  hpw : pb + (bits + g - 1) / g * (L + 1) ≤ wb
  hwo : wb + (bits + g - 1) / g * (L + 1) ≤ ob
  hoz : ob + (bits + g - 1) / g * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + nW * laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hgL : g < L
  hL2 : L < 2 * g
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)

section MRCall

variable {dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb : Nat}

theorem mrg_P (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb) :
    0 < (bits + g - 1) / g :=
  Nat.div_pos (by have := G.hb; omega) G.hg

/-- the source and target registers of pass `pass` of multiplication `m` -/
theorem mrg_ts (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb) (m : Nat) :
    (pb + ((m + pass + 1) % 2) * (wb - pb) = wb ∧ pb + ((m + pass) % 2) * (wb - pb) = pb) ∨
      (pb + ((m + pass + 1) % 2) * (wb - pb) = pb ∧
        pb + ((m + pass) % 2) * (wb - pb) = wb) := by
  have hpw := G.hpw
  rcases Nat.mod_two_eq_zero_or_one (m + pass) with h | h
  · have h1 : (m + pass + 1) % 2 = 1 := by omega
    rw [h, h1]; left; omega
  · have h1 : (m + pass + 1) % 2 = 0 := by omega
    rw [h, h1]; right; omega

theorem mrg_lay (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb) (m : Nat) :
    MRLay dim W ((bits + g - 1) / g) g L pb wb ob (pb + ((m + pass + 1) % 2) * (wb - pb))
      (pb + ((m + pass) % 2) * (wb - pb)) az eb ew nW wE wM ctrl cb :=
  ⟨G.hwE, G.hwM, mrg_P G, G.hg, G.hgL, G.hL2, G.hpw, G.hwo, G.hoz, G.hze, G.hec, G.hcc, G.hcbd,
    mrg_ts G m⟩

theorem mrg_rw (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb) (m : Nat) :
    RwGeom dim ((bits + g - 1) / g) g L (pb + ((m + pass) % 2) * (wb - pb)) ob :=
  mr_geom (mrg_lay (m := m) G)

/-- window `k`'s requires, from the pass's -/
theorem mrg_lr (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb) (m : Nat)
    {k : Nat} (hk : k < nW) :
    LRGeom dim W bits g L (pb + ((m + pass) % 2) * (wb - pb))
      (pb + ((m + pass + 1) % 2) * (wb - pb)) ob az eb ew k ctrl (cb + k * laM (wE + wM) W)
      wE wM := by
  have hts := mrg_ts G m
  have hpw := G.hpw
  have hwo := G.hwo
  have hoz := G.hoz
  have hze := G.hze
  have hec := G.hec
  have hcc := G.hcc
  have hcbd := G.hcbd
  have hkM : (k + 1) * laM (wE + wM) W ≤ nW * laM (wE + wM) W := Nat.mul_le_mul_right _ hk
  have e3 : (k + 1) * laM (wE + wM) W = k * laM (wE + wM) W + laM (wE + wM) W :=
    Nat.succ_mul _ _
  have e4 : (ew + 1) * wE = ew * wE + wE := Nat.succ_mul ew wE
  rcases hts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
  exact ⟨G.hwE, G.hwM, by omega, by omega, G.hec, by omega, by omega, by omega, by omega, G.hcd,
    by omega, by omega, G.hb, G.hg, by have := G.hgL; omega, le_of_lt G.hgL, G.hW, G.hWP⟩

end MRCall

/-- the requires, decoded -/
theorem mr_reqGeom (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat} {T tb : Nat → Nat}
    (hc : Binds c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds newDefs (F + 8) c rwMA.requires) :
    MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb ∧
      (∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) → T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
          T tb) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7o, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h14
  have hb := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h13
  have hwM := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h2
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
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) h1, hwM,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h3,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "pass" pass) _) (evalF_lit_any _ _ _ _) h4,
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) h7o,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _) hNZ)
      (v _ _ _ (hc.get "eBase" eb) _) h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _)
        h9,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) h10,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h11,
    le_of_holds _ _ _ _ _ _ _ (mrHI_value (F + 4) c hc) (v _ _ _ (hc.get "dim" dim) _) h12, hb,
    hg,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) h15,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) h16,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h17,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_mr hc) hg)) h18⟩,
    ?_, ?_⟩
  · intro k hk a ha
    have hck := hc.bind "k" (by simp) (k : ℂ)
    have e19 := h19 k (by rw [valN_toN (hnv _)]; exact hk)
    have hwv : toN (SExpr.evalF newDefs (F + 8) (c.withVar "k" (k : ℂ)) ((SExpr.lit 2).pow
        ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e19 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8) ((c.withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (maOE.add (.var "a"))) = ((T (((2 * m + pass) * nW + k) * tSize + a) : Nat) :
          ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _
        (maO_value (m := m) (pass := pass) (nW := nW) (tSize := tSize) _
          (hca.mono (by simp)) (lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)) _ _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx
  · intro k hk
    have hck := hc.bind "k" (by simp) (k : ℂ)
    exact tbar_decode (F + 4) (c.withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := pass) (nW := nW) (tSize := tSize) c
        (hc.mono (by simp)) k) harrT harr
      ((h20 k (by rw [valN_toN (hnv _)]; exact hk)))

/-- the requires, from the geometry, the entry bounds and the packed table laws -/
theorem mr_req (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat} {T tb : Nat → Nat}
    (hc : Binds c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb)
    (hTW : ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
        T tb) :
    SProp'.holds newDefs (F + 8) c rwMA.requires := by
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
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (hnv _) G.hnW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "pass" pass) _) (evalF_lit_any _ _ _ _) G.hpass,
    holds_eq _ _ _ _ _ _ _ (hnv _) hcd G.hnWc,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) G.hpw,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) G.hwo,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) G.hoz,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _) hNZ)
      (v _ _ _ (hc.get "eBase" eb) _) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _)
      G.hec,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) G.hcc,
    holds_le _ _ _ _ _ _ _ (mrHI_value (F + 4) c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hgL,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) G.hL2,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_mr hc) G.hg)) G.hWP,
    ?_, ?_⟩
  · intro k hk a ha
    rw [valN_toN (hnv _)] at hk
    have hck := hc.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 8) (c.withVar "k" (k : ℂ)) ((SExpr.lit 2).pow
        ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8) ((c.withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (maOE.add (.var "a"))) = ((T (((2 * m + pass) * nW + k) * tSize + a) : Nat) :
          ℂ) := by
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
    exact (tbar_encode (F + 4) (c.withVar "k" (k : ℂ))
      (hck.get "W" W) (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide)
        (by decide) (by decide) (by decide)) (maO_reads (m := m) (pass := pass) (nW := nW)
        (tSize := tSize) c (hc.mono (by simp)) k) harrT harr (hTab k hk))

end FormalRV.Audit.GidneyEkera2021.Runway
