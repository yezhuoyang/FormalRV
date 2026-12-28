import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRowRw
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupRow

/-!
# The `requires` and layout of `gLaRwAtLoaded` with a folded source

This module states the `requires` of `gLaRwAtLoaded` with a folded source register over values
(`LRGeom`), derives the layout its five-row chain uses (`lr_lay`), and converts between the parsed
`requires` and the decoded layout, entry bound and packed table law (`lr_geom`, `lr_req`).
-/

set_option autoImplicit false

/-! ## `gLaRwAtLoaded` with a folded source: requires, lowering, parsed call, row action -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.SharedGadgets.SemanticProof (copyWindowN)
open FormalRV.QParamSpec.GenvCongr FormalRV.Audit.GidneyEkera2021.FullState
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.SharedGadgets.WordContract

/-- the requires, as stated, over the values -/
structure LRGeom (dim W bits g L sb tg ob az eb ew k ctrl cb wE wM : Nat) : Prop where
  hwE : 0 < wE
  hwM : 0 < wM
  hst : sb + (bits + g - 1) / g * (L + 1) ≤ tg ∨ tg + (bits + g - 1) / g * (L + 1) ≤ sb
  hze : az + lwS wE wM ≤ eb + ew * wE
  hec : eb + (ew + 1) * wE ≤ ctrl
  hto : tg + (bits + g - 1) / g * (L + 1) ≤ ob
  hso : sb + (bits + g - 1) / g * (L + 1) ≤ ob
  hoz : ob + (bits + g - 1) / g * (L + 1) ≤ az
  hzc : az + lwS wE wM ≤ ctrl
  hcd : ctrl < dim
  hcc : ctrl < cb
  hcbd : cb + laM (wE + wM) W ≤ dim
  hb : 0 < bits
  hg : 0 < g
  hL : 0 < L
  hgL : g ≤ L
  hW : 0 < W
  hWP : W ≤ g * ((bits + g - 1) / g)

/-- the layout the chain uses -/
theorem lr_lay {dim W bits g L sb tg ob az eb ew k ctrl cb wE wM : Nat}
    (G : LRGeom dim W bits g L sb tg ob az eb ew k ctrl cb wE wM) :
    LRLay dim W g L ((bits + g - 1) / g) tg ob az ctrl cb eb ew sb wE wM := by
  have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
    rfl
  have e1 : (ew + 1) * wE = ew * wE + wE := by ring
  have := G.hst
  have := G.hze
  have := G.hec
  have := G.hto
  have := G.hso
  have := G.hoz
  have := G.hzc
  have e2 : (bits + g - 1) / g * (L + 1) = (bits + g - 1) / g * L + (bits + g - 1) / g := by ring
  have : 0 ≤ (bits + g - 1) / g := Nat.zero_le _
  refine ⟨G.hwE, G.hwM, ⟨G.hg, G.hL, by have := G.hwE; have := G.hwM; omega, G.hW, G.hgL, G.hWP,
    by omega, by omega, by omega, by omega, by omega, by omega, G.hcc, G.hcbd⟩, G.hze, by omega,
    G.hso, G.hst⟩

/-- the requires, decoded: the layout, the entry bound and the packed table law -/
theorem lr_geom (F : Nat) (c : Ctx) {dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat}
    {T tb : Nat → Nat}
    (hc : Binds c (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr0 : SProp'.holds newDefs (F + 4) c rwLA.requires) :
    LRGeom dim W bits g L sb tg ob az eb ew k ctrl cb wE wM ∧
      (∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W) ∧
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb := by
  have hr := hr0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h14
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg
  have hzz := evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) (F + 4))
    (lwZs_value (F + 1) c hc)
  refine ⟨⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) h1,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) h2,
    ?_,
    le_of_holds _ _ _ _ _ _ _ hzz (aff_value _ _ _ _ _ _ eb ew wE (hc.get "eBase" eb)
      (hc.get "eWin" ew) (hc.get "wExp" wE)) h4,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _)
        h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "tgtBase" tg) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "srcBase" sb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) h8,
    le_of_holds _ _ _ _ _ _ _ hzz (v _ _ _ (hc.get "ctrl" ctrl) _) h9,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) h10,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h11,
    le_of_holds _ _ _ _ _ _ _ (lwHI_value F c hc) (v _ _ _ (hc.get "dim" dim) _) h12,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) h13, hg,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "pieceLen" L) _) h15,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) h16,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h17,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (lwPc_value (F + 2) c hc hg)) h18⟩,
    ?_,
    tbar_decode F c (hc.get "W" W) (readsAt_add (hc.get "wExp" wE) (hc.get "wMul" wM)
      (by decide) (by decide) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr h20⟩
  · rcases h3 with h | h
    · exact Or.inl (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "srcBase" sb) _) hrw) (v _ _ _ (hc.get "tgtBase" tg) _) h)
    · exact Or.inr (le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "tgtBase" tg) _) hrw) (v _ _ _ (hc.get "srcBase" sb) _) h)
  · intro a ha
    have hca := hc.bind "a" (by simp) (a : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 4) c ((SExpr.lit 2).pow
        ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (lwW_value c hc _ _))
    have hx := (h19 a (by rw [hwv]; exact ha)).2
    have hidx : SExpr.evalF newDefs (F + 4) (c.withVar "a" (a : ℂ))
        (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact lt_of_holds _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx

/-- the requires, from the layout, the entry bound and the packed table law -/
theorem lr_req (F : Nat) (c : Ctx) {dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat}
    {T tb : Nat → Nat}
    (hc : Binds c (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LRGeom dim W bits g L sb tg ob az eb ew k ctrl cb wE wM)
    (hTW : ∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W)
    (hT : UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb) :
    SProp'.holds newDefs (F + 4) c rwLA.requires := by
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hrw := slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have how := slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
    new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
    (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hg
  have hzz := evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrZone" az) (F + 4))
    (lwZs_value (F + 1) c hc)
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wExp" wE) _) G.hwE,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "wMul" wM) _) G.hwM,
    ?_,
    holds_le _ _ _ _ _ _ _ hzz (aff_value _ _ _ _ _ _ eb ew wE (hc.get "eBase" eb)
      (hc.get "eWin" ew) (hc.get "wExp" wE)) G.hze,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eBase" eb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "eWin" ew) _)
        (evalF_lit_any _ _ _ _)) (v _ _ _ (hc.get "wExp" wE) _))) (v _ _ _ (hc.get "ctrl" ctrl) _)
      G.hec,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "tgtBase" tg) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) G.hto,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "srcBase" sb) _) hrw)
      (v _ _ _ (hc.get "outBase" ob) _) G.hso,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _) how)
      (v _ _ _ (hc.get "addrZone" az) _) G.hoz,
    holds_le _ _ _ _ _ _ _ hzz (v _ _ _ (hc.get "ctrl" ctrl) _) G.hzc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _) G.hcd,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) G.hcc,
    holds_le _ _ _ _ _ _ _ (lwHI_value F c hc) (v _ _ _ (hc.get "dim" dim) _) G.hcbd,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "bits" bits) _) G.hb,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) G.hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "pieceLen" L) _) G.hL,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) G.hgL,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) G.hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (lwPc_value (F + 2) c hc G.hg))
      G.hWP,
    ?_,
    tbar_encode F c (hc.get "W" W) (readsAt_add (hc.get "wExp" wE) (hc.get "wMul" wM)
      (by decide) (by decide) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT⟩
  · rcases G.hst with h | h
    · exact Or.inl (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "srcBase" sb) _) hrw) (v _ _ _ (hc.get "tgtBase" tg) _) h)
    · exact Or.inr (holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (v _ _ _ (hc.get "tgtBase" tg) _) hrw) (v _ _ _ (hc.get "srcBase" sb) _) h)
  · intro a ha
    have hca := hc.bind "a" (by simp) (a : ℂ)
    have hwv : toN (SExpr.evalF newDefs (F + 4) c ((SExpr.lit 2).pow
        ((SExpr.var "wExp").add (.var "wMul")))) = 2 ^ (wE + wM) :=
      valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (lwW_value c hc _ _))
    rw [hwv] at ha
    have hidx : SExpr.evalF newDefs (F + 4) (c.withVar "a" (a : ℂ))
        (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
      rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
        (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
      exact harrT _
    exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
      holds_lt _ _ _ _ _ _ _ hidx
        (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) (hTW a ha)⟩

end FormalRV.Audit.GidneyEkera2021.Runway
