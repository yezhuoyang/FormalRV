import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulRwRow

/-!
# Parsed call and row action of `gMultiplicationRwLoaded` with runways

This module states the `requires` of the runway multiplication `gMultiplicationRwLoaded` over values
(`RMGeom`), derives each pass's `requires` at its record base (`rm_maGeom`) and converts between the
parsed `requires` and the geometry (`rm_reqGeom`, `rm_req`). It proves the parsed call and its row from
the two passes' rows (`rm_parsedCall`) and reads the row's marginal action from the row alone
(`rm_rowAction`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gMultiplicationRwLoaded` with runways: requires, parsed call, row action -/

namespace GERunway

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open CxGenvCongr GEFullStatePilot GEWordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-- the requires, as stated, over the values -/
structure RMGeom (dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb : Nat) : Prop where
  hnW : 0 < nW
  hwM : 0 < wM
  hwE : 0 < wE
  hnWc : nW = (vwWidthN ((bits + g - 1) / g) g L + wM - 1) / wM
  hpw : pb + (bits + g - 1) / g * (L + 1) ≤ wb
  hwo : wb + (bits + g - 1) / g * (L + 1) ≤ ob
  hoz : ob + (bits + g - 1) / g * (L + 1) ≤ az
  hze : az + lwS wE wM ≤ eb
  hec : eb + (ew + 1) * wE ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + 2 * nW * laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hgL : g < L
  hL2 : L < 2 * g
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)

section RMCall

variable {dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb : Nat}

/-- pass `p`'s requires, at its record base `cbp` -/
theorem rm_maGeom (G : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb) {p : Nat}
    (hp : p < 2) {cbp : Nat} (h1 : cb ≤ cbp) (h2 : cbp + nW * laM (wE + wM) W ≤ dim) :
    MRGeom dim W bits g L pb wb ob az eb ew p nW wE wM ctrl cbp :=
  ⟨G.hnW, G.hwM, G.hwE, hp, G.hnWc, G.hpw, G.hwo, G.hoz, G.hze, G.hec, G.hcd,
    by have := G.hcc; omega, h2, G.hb, G.hg, G.hgL, G.hL2, G.hW, G.hWP⟩

theorem rm_lay (G : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb) (m : Nat) :
    RMLay dim W ((bits + g - 1) / g) g L pb wb ob (pb + ((m + 0 + 1) % 2) * (wb - pb))
      (pb + ((m + 0) % 2) * (wb - pb)) az eb ew m nW wE wM ctrl cb := by
  have hpw := G.hpw
  refine ⟨G.hwE, G.hwM, Nat.div_pos (by have := G.hb; omega) G.hg, G.hpw, G.hwo, G.hoz,
    G.hze, G.hec,
    G.hcc, G.hcbd, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h0 : (m + 0) % 2 = 0 := by omega
    have h1 : (m + 0 + 1) % 2 = 1 := by omega
    rw [h0, h1]
    left
    exact ⟨h, by omega, by omega⟩
  · have h0 : (m + 0) % 2 = 1 := by omega
    have h1 : (m + 0 + 1) % 2 = 0 := by omega
    rw [h0, h1]
    right
    exact ⟨h, by omega, by omega⟩

end RMCall

/-- the requires, decoded -/
theorem rm_reqGeom (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat} {T tb : Nat → Nat}
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds newDefs (F + 8) c rwMul.requires) :
    RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb ∧
      (∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h6o, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h13
  have hb := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h12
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
    eq_of_holds _ _ _ _ _ _ _ (hnv _) hcd h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "pBase" pb) _) hrw)
      (v _ _ _ (hc.get "wBase" wb) _) h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "wBase" wb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) h6o,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) _) hNZ)
      (v _ _ _ (hc.get "eBase" eb) _) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _) h8,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) h9,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h10,
    le_of_holds _ _ _ _ _ _ _ (rmHI_value (F + 4) c hc) (v _ _ _ (hc.get "dim" dim) _) h11, hb,
    hg,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) h14,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) h15,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h16,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_rm hc) hg)) h17⟩, ?_, ?_⟩
  · intro p hp k hk a ha
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maBinds dim wE wM W bits g L pb wb az eb ew m p nWin nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    have e18 := h18 p (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
      (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 8) ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    have hx := (e18 a (by rw [hwv]; exact ha)).2
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8)
        (((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (maOE.add (.var "a"))) =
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
        (maBinds dim wE wM W bits g L pb wb az eb ew m p nWin nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact tbar_decode (F + 4) ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr
      ((h19 p (by rw [valN_toN (evalF_lit_any _ _ _ _)]; exact hp) k
          (by rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)]; exact hk)))

/-- the requires, from the geometry, the entry bounds and the packed table laws -/
theorem rm_req (F : Nat) (c : Ctx)
    {dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat} {T tb : Nat → Nat}
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (hTW : ∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
      T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W)
    (hTab : ∀ p, p < 2 → ∀ k, k < nW →
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
        T tb) :
    SProp'.holds newDefs (F + 8) c rwMul.requires := by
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
    holds_le _ _ _ _ _ _ _ (rmHI_value (F + 4) c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hgL,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "pieceLen" L) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _)) G.hL2,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _)
        (mrPc_value (F + 6) c (rz_of_rm hc) G.hg)) G.hWP, ?_, ?_⟩
  · intro p hp k hk a ha
    rw [valN_toN (evalF_lit_any _ _ _ _)] at hp
    have hcp : Binds (c.withVar "pass" (p : ℂ))
        (maBinds dim wE wM W bits g L pb wb az eb ew m p nWin nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 8) ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ))
        ((SExpr.lit 2).pow ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (maW_value _ (hck.get "wExp" wE)
        (hck.get "wMul" wM) _ _))
    rw [hwv] at ha
    have hca := hck.bind "a" (by simp) (a : ℂ)
    have hidx : SExpr.evalF newDefs (F + 8)
        (((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)).withVar "a" (a : ℂ))
        (.idx "T" (maOE.add (.var "a"))) =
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
        (maBinds dim wE wM W bits g L pb wb az eb ew m p nWin nW tSize ctrl cb) :=
      (hc.push "pass" p (by simp)).mono (by simp)
    rw [valN_toN (v _ _ _ (hcp.get "numWinMul" nW) _)] at hk
    have hck := hcp.bind "k" (by simp) (k : ℂ)
    exact (tbar_encode (F + 4)
      ((c.withVar "pass" (p : ℂ)).withVar "k" (k : ℂ)) (hck.get "W" W)
      (readsAt_add (hck.get "wExp" wE) (hck.get "wMul" wM) (by decide) (by decide) (by decide)
        (by decide)) (maO_reads (m := m) (pass := p) (nW := nW) (tSize := tSize) _
        (hcp.mono (by simp)) k) harrT harr (hTab p hp k hk))

/-- **`gMultiplicationRwLoaded` with runways, the parsed call and its row**, from its two
passes' rows. -/
theorem rm_parsedCall (F G dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize, GExpr.lit ctrl,
            GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwMul newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) c dim C := by
  have b0 : Binds (bindCtx c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m 0 nWin nW tSize ctrl
      cb)) (mrBinds dim wE wM W bits g L pb wb ob az eb ew m 0 nWin nW tSize ctrl cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b1 : Binds (bindCtx c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m 1 nWin nW tSize ctrl
      (cb + nW * laM (wE + wM) W))) (mrBinds dim wE wM W bits g L pb wb ob az eb ew m 1 nWin nW
        tSize ctrl (cb + nW * laM (wE + wM) W)) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C0, l0, r0⟩ := mr_parsedCall F G dim wE wM W bits g L pb wb ob az eb ew m 0 nWin nW tSize
    ctrl cb T tb _ b0 aenv hT htb harrT harr eenv venv
  obtain ⟨C1, l1, r1⟩ := mr_parsedCall F G dim wE wM W bits g L pb wb ob az eb ew m 1 nWin nW tSize
    ctrl (cb + nW * laM (wE + wM) W) T tb _ b1 aenv hT htb harrT harr eenv venv
  refine ⟨Com.useq C0 C1, ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (G + 6 * (wE + wM) + 40) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize, GExpr.lit ctrl,
            GExpr.lit cb]
          MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (G + 6 * (wE + wM) + 38) eenv
            (Circ.call "gMultiplyAddRwLoaded"
              [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
                GExpr.lit m, GExpr.lit 0, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize,
                GExpr.lit ctrl, GExpr.lit cb] MapExpr.idM))
          (elabAt geGadgets aenv (G + 6 * (wE + wM) + 38) eenv
            (Circ.call "gMultiplyAddRwLoaded"
              [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
                GExpr.lit m, GExpr.lit 1, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize,
                GExpr.lit ctrl, GExpr.lit (cb + nW * maStrN wE wM W)] MapExpr.idM)) := rfl
    rw [hseq, maStr_eq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ l0 l1
  have hx := fun g' z ↦ hc.word (by simp) g' z
  by_cases hG : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb ∧
      (∀ p, p < 2 → ∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + p) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ p, p < 2 → ∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + p) * nW + k) * tSize)
          T tb)
  · obtain ⟨G0, hTW, hTab⟩ := hG
    have LY := rm_lay G0 m
    have hcbd := G0.hcbd
    have e2 : 2 * nW * laM (wE + wM) W = nW * laM (wE + wM) W + nW * laM (wE + wM) W := by ring
    have MG0 := rm_maGeom G0 (p := 0) (by norm_num) le_rfl (by omega)
    have MG1 := rm_maGeom G0 (p := 1) (by norm_num) (cbp := cb + nW * laM (wE + wM) W)
      (by omega) (by omega)
    have m0 := mr_rowAction F dim wE wM W bits g L pb wb ob az eb ew m 0 nWin nW tSize ctrl cb T _
      b0
      harrT MG0 (fun g' ↦ mr_req (F + 3 * ((bits + g - 1) / g - 1) + 3) _ (b0.amp g') harrT harr
        MG0 (fun k hk a ha ↦ hTW 0 (by norm_num) k hk a ha)
        (fun k hk ↦ hTab 0 (by norm_num) k hk)) C0 r0
    have m1 := mr_rowAction F dim wE wM W bits g L pb wb ob az eb ew m 1 nWin nW tSize ctrl
      (cb + nW * laM (wE + wM) W) T _ b1 harrT MG1 (fun g' ↦ mr_req
        (F + 3 * ((bits + g - 1) / g - 1) + 3) _ (b1.amp g') harrT harr MG1
        (fun k hk a ha ↦ hTW 1 (by norm_num) k hk a ha)
        (fun k hk ↦ hTab 1 (by norm_num) k hk)) C1 r1
    rw [show (m + 1 + 1) % 2 = (m + 0) % 2 by omega,
      show (m + 1) % 2 = (m + 0 + 1) % 2 by omega] at m1
    exact block_of_gapState rwMul newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) dim c _ rmPreE
      (.var "cb") mulHI rmQE
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (2 * nW * laM (wE + wM) W))
      (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m nW tSize
        wE wM) cb (cb + 2 * nW * laM (wE + wM) W)
      rm_binders rm_assumes rm_ensures (hc.get "dim" dim) (by omega) hcbd
      (fun g' _ z ↦ rmPreE_value (F + 3 * ((bits + g - 1) / g - 1) + 6) _ (hx g' z)
        (wordVar c g' z) G0.hg)
      (fun g' _ z ↦ rmQE_value F _ (hx g' z) harrT (wordVar c g' z) G0.hb G0.hg
        (le_of_lt G0.hgL))
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
      (fun g' _ z ↦ rmHI_value (F + 3 * ((bits + g - 1) / g - 1) + 10) _ (hx g' z))
      (fun g' _ ↦ rm_chain LY C0 C1 m0 m1 g')
  · exact block_of_not_req rwMul newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) dim c _
      rm_binders
      (fun g' hr ↦ hG (rm_reqGeom (F + 3 * ((bits + g - 1) / g - 1) + 6) _ (hc.amp g') harrT
        harr hr))

/-- the runway `gMultiplicationRwLoaded` row's marginal action, read from the row alone -/
theorem rm_rowAction (F dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb : Nat)
    (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (rmBinds dim wE wM W bits g L pb wb ob az eb ew m nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : RMGeom dim W bits g L pb wb ob az eb ew nW wE wM ctrl cb)
    (hreq : ∀ g', SProp'.holds newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) (ampCtx c g')
      rwMul.requires)
    (C : BaseCom dim)
    (hrow : Block rwMul newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) c dim C) :
    MargAction C
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb
        (2 * nW * laM (wE + wM) W))
      (restWires dim (gapWires dim cb (cb + 2 * nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl
        (eb + ew * wE) m nW tSize wE wM z) cb (cb + 2 * nW * laM (wE + wM) W - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  exact margAction_of_gapBlock rwMul newDefs (F + 3 * ((bits + g - 1) / g - 1) + 14) dim c C
    rmPreE (.var "cb") mulHI rmQE
    (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb (2 * nW * laM (wE + wM) W))
    (rmQN T ((bits + g - 1) / g) g L pb wb ob az (lwS wE wM) ctrl (eb + ew * wE) m nW tSize wE
      wM) cb (cb + 2 * nW * laM (wE + wM) W)
    rm_binders rm_assumes rm_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ rmPreE_value (F + 3 * ((bits + g - 1) / g - 1) + 6) _ (hx g' z)
      (wordVar c g' z) G.hg)
    (fun g' _ z ↦ rmQE_value F _ (hx g' z) harrT (wordVar c g' z) G.hb G.hg (le_of_lt G.hgL))
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ rmHI_value (F + 3 * ((bits + g - 1) / g - 1) + 10) _ (hx g' z))
    hreq hrow

end GERunway

#verify_clean GERunway.rm_parsedCall
