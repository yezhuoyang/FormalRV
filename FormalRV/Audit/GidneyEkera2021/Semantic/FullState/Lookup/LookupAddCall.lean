import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddSupport
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupSemantic

/-!
# Parsed call and row action of `gLaRunwayAt`

This module proves the parsed call of the lookup-add gadget `gLaRunwayAt` from its three calls' rows
(`la_parsedCall`, with `la_lower` showing the call is the three parsed calls in sequence) and reads
the row's marginal action from the row alone (`la_rowAction`). `la_geom` and `la_req` convert
between the parsed `requires` and the decoded layout, entry bound and packed table law.
-/

set_option autoImplicit false

/-! ### `gLaRunwayAt`: requires, lowering, parsed call, row action -/

namespace FormalRV.Audit.GidneyEkera2021.FullState

open FormalRV.Audit.SharedGadgets.FullState
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some arrAt)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open Matrix

/-- the requires, decoded: the layout, the entry bound and the packed table law -/
theorem la_geom (F : Nat) (c : Ctx) {dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hr : SProp'.holds newDefs (F + 4) c newLA.requires) :
    LAGeom dim W g L ((bits + g - 1) / g) rb ob w ab anc pl ph ctrl cb ∧
      (∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) ∧ UNLTable W (w / 2) (w - w / 2) tv T tb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hr
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hcN := laBinds_sub hc
  have hg := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) h1
  refine ⟨⟨hg, lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "pieceLen" L) _)
    h2, lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) h3,
    lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) h4,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) h5,
    le_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (laPc_value (F + 2) c hcN hg)) h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "runBase" rb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (laPc_value (F + 2) c hcN hg) (v _ _ _ (hc.get "pieceLen" L) _)))
      (v _ _ _ (hc.get "outBase" ob) _) h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _)
      (slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
        (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg))
      (v _ _ _ (hc.get "addrBase" ab) _) h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ancBase" anc) _) h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ppHigh" ph) _) h11,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ctrl" ctrl) _) h12,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) h14,
    le_of_holds _ _ _ _ _ _ _ (laHI_value F c hcN) (v _ _ _ (hc.get "dim" dim) _) h15⟩, ?_,
    tbar_decode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr h17⟩
  intro a ha
  have hca : Binds (c.withVar "a" (a : ℂ))
      (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb) :=
    hc.bind "a" (fun p hp he ↦ (show "a" ∉ ["dim", "w", "W", "bits", "gSep", "pieceLen",
      "addrBase", "ancBase", "ppLow", "ppHigh", "runBase", "ctrl", "tOff", "cb", "outBase"]
      by decide)
      (by rw [← he]; exact List.mem_map_of_mem hp)) (a : ℂ)
  have hwv : toN (SExpr.evalF newDefs (F + 4) c ((SExpr.lit 2).pow (.var "w"))) = 2 ^ w :=
    valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _))
  have hx := (h16 a (by rw [hwv]; exact ha)).2
  have hidx : SExpr.evalF newDefs (F + 4) (c.withVar "a" (a : ℂ))
      (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
    exact harrT _
  exact lt_of_holds _ _ _ _ _ _ _ hidx
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) hx

#verify_clean la_geom

/-- the requires, from the layout, the entry bound and the packed table law -/
theorem la_req (F : Nat) (c : Ctx) {dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : LAGeom dim W g L ((bits + g - 1) / g) rb ob w ab anc pl ph ctrl cb)
    (hTW : ∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) (hT : UNLTable W (w / 2) (w - w / 2) tv T tb) :
    SProp'.holds newDefs (F + 4) c newLA.requires := by
  have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hcN := laBinds_sub hc
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "gSep" g) _) hg,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "pieceLen" L) _) hL,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) hw,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) hW,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hgL,
    holds_le _ _ _ _ _ _ _ (v _ _ _ (hc.get "W" W) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "gSep" g) _) (laPc_value (F + 2) c hcN hg)) hWP,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "runBase" rb) _)
      (evalF_mul_nat _ _ _ _ _ _ _ (laPc_value (F + 2) c hcN hg) (v _ _ _ (hc.get "pieceLen" L) _)))
      (v _ _ _ (hc.get "outBase" ob) _) hro,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "outBase" ob) _)
      (slotWidth_value newDefs "outWidth" new_outWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup (F + 1) c _ _ _ bits g L (v _ _ _ (hc.get "bits" bits) _)
        (v _ _ _ (hc.get "gSep" g) _) (v _ _ _ (hc.get "pieceLen" L) _) hg))
      (v _ _ _ (hc.get "addrBase" ab) _) hoa,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ancBase" anc) _) hab,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ancBase" anc) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) hap,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ppHigh" ph) _) hlh,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _)
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 3) c (hc.get "w" w))))
      (v _ _ _ (hc.get "ctrl" ctrl) _) hhc,
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "dim" dim) _)
      (by have : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl; omega),
    holds_lt _ _ _ _ _ _ _ (v _ _ _ (hc.get "ctrl" ctrl) _) (v _ _ _ (hc.get "cb" cb) _) hcc,
    holds_le _ _ _ _ _ _ _ (laHI_value F c hcN) (v _ _ _ (hc.get "dim" dim) _) hcbd, ?_,
    tbar_encode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT⟩
  intro a ha
  have hca : Binds (c.withVar "a" (a : ℂ))
      (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb) :=
    hc.bind "a" (fun p hp he ↦ (show "a" ∉ ["dim", "w", "W", "bits", "gSep", "pieceLen",
      "addrBase", "ancBase", "ppLow", "ppHigh", "runBase", "ctrl", "tOff", "cb", "outBase"]
      by decide)
      (by rw [← he]; exact List.mem_map_of_mem hp)) (a : ℂ)
  rw [valN_toN (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _))] at ha
  have hidx : SExpr.evalF newDefs (F + 4) (c.withVar "a" (a : ℂ))
      (.idx "T" ((SExpr.var "tOff").add (.var "a"))) = ((T (tv + a) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hca.get "tOff" tv) _)
      (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))]
    exact harrT _
  exact ⟨holds_le _ _ _ _ _ 0 _ (evalF_lit_any _ _ _ _) hidx (Nat.zero_le _),
    holds_lt _ _ _ _ _ _ _ hidx
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (v _ _ _ (hca.get "W" W) _)) (hTW a ha)⟩

#verify_clean la_req

/-- the parsed call is the three parsed calls in sequence -/
theorem la_lower (dim w W bits g L ab anc pl ph rb ob ctrl tv cb G : Nat) (aenv : ArrEnv)
    (env venv : VarEnv) (C1 C2 C3 : BaseCom dim)
    (h1 : (elabAt geGadgets aenv (G + 6 * w + 28) env (Circ.call "unaryQROMSegCoh"
      [GExpr.lit w, GExpr.lit W, GExpr.lit ab, GExpr.lit anc,
        GExpr.lit ob, GExpr.lit 1, GExpr.lit g, GExpr.lit (L + 1),
        GExpr.lit ctrl, GExpr.lit 0, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim
        venv 0 = some C1)
    (h2 : (elabAt geGadgets aenv (G + 6 * w + 27) env (Circ.call "gRunwayAdd"
      [GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit rb, GExpr.lit ob] MapExpr.idM)).toBaseCom
        aenv dim
        venv 0 = some C2)
    (h3 : (elabAt geGadgets aenv (G + 6 * w + 27) env (Circ.call "ge2021Unlookup"
      [GExpr.lit W, GExpr.lit ob, GExpr.lit 1, GExpr.lit g,
        GExpr.lit (L + 1), GExpr.lit w, GExpr.lit ab, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv,
        GExpr.lit (cb + 2 ^ w - 1)] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C3) :
    (elabAt geGadgets aenv (G + 6 * w + 30) env
      (Circ.call "gLaRunwayAt"
        [.lit w, .lit W, .lit bits, .lit g, .lit L, .lit ab, .lit anc, .lit pl, .lit ph, .lit rb,
          .lit ob, .lit ctrl, .lit tv, .lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (Com.useq C1 (Com.useq C2 C3)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ :=
    FormalRV.Audit.GidneyEkera2021.ResourceProof.gLaRunwayAt_defines
  obtain ⟨du, hu, _, _⟩ := FormalRV.Audit.GidneyEkera2021.ResourceProof.unaryQROMSegCoh_defines
  obtain ⟨dr, hr, _, _⟩ := FormalRV.Audit.GidneyEkera2021.ResourceProof.gRunwayAdd_defines
  obtain ⟨dl, hl, _, _⟩ := FormalRV.Audit.GidneyEkera2021.ResourceProof.ge2021Unlookup_defines
  rw [← geGadgets_same] at hfind hu hr hl
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit w, .lit W, .lit bits, .lit g, .lit L, .lit ab, .lit anc, .lit pl, .lit ph,
        .lit rb, .lit ob, .lit ctrl, .lit tv, .lit cb].map
          (fun e => GExpr.lit (e.eval env aenv)))) =
      FormalRV.Audit.GidneyEkera2021.ResourceProof.laRunwayBody (.lit w) (.lit W) (.lit bits)
        (.lit g) (.lit L) (.lit ab) (.lit anc) (.lit pl) (.lit ph) (.lit rb) (.lit ob) (.lit ctrl)
        (.lit tv) (.lit cb) := by
    rw [hparams, hbody]; rfl
  rw [show G + 6 * w + 30 = G + 6 * w + 29 + 1 from rfl,
    FormalRV.QParam.elab_call_idM geGadgets aenv (G + 6 * w + 29) env hfind _ rfl, hsub]
  unfold FormalRV.Audit.GidneyEkera2021.ResourceProof.laRunwayBody
  rw [show G + 6 * w + 29 = G + 6 * w + 28 + 1 from rfl, FormalRV.QParam.elab_seq,
    show G + 6 * w + 28 = G + 6 * w + 27 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_)
  · rw [call_lit_bridge hu (G + 6 * w + 27) aenv env _ _ rfl]; exact h1
  · rw [show G + 6 * w + 27 = G + 6 * w + 26 + 1 from rfl,
      call_lit_bridge hr (G + 6 * w + 26) aenv env _ _ rfl]; exact h2
  · rw [show G + 6 * w + 27 = G + 6 * w + 26 + 1 from rfl,
      call_lit_bridge hl (G + 6 * w + 26) aenv env _ _ rfl]; exact h3

/-- **`gLaRunwayAt`, the parsed call and its row**, from its three calls' rows. -/
theorem la_parsedCall (F G dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb)) (aenv : ArrEnv)
    (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6 * w + 30) eenv
        (Circ.call "gLaRunwayAt"
          [GExpr.lit w, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit ab,
            GExpr.lit anc, GExpr.lit pl, GExpr.lit ph, GExpr.lit rb, GExpr.lit ob, GExpr.lit ctrl,
            GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newLA newDefs (F + 9) c dim C := by
  have b1 : Binds (bindCtx c (uqBinds dim w W ab anc ob 1 g (L + 1)
      ctrl 0 tv cb)) (uqBinds dim w W ab anc ob 1 g (L + 1) ctrl 0 tv
        cb) := by simp [Binds, bindCtx, Ctx.lookupVar]
  have b2 : Binds (bindCtx c (rwaBinds dim bits g L rb ob)) (rwaBinds dim bits g L rb ob) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b3 : Binds (bindCtx c (unlBinds dim W ob 1 g (L + 1) w ab pl ph
      tv (cb + 2 ^ w - 1))) (unlBinds dim W ob 1 g (L + 1) w ab pl ph
        tv (cb + 2 ^ w - 1)) := by simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, r1⟩ := uq_parsedCall w F (G + 20) dim W ab anc ob 1 g
    (L + 1) ctrl 0 tv cb T _ b1 aenv hT harrT eenv venv
  obtain ⟨C2, l2, r2⟩ := rwa_parsedCall (G + 6 * w + 16) dim bits g L rb ob _ b2 aenv eenv venv
  obtain ⟨C3, l3, r3, -⟩ := unl_parsedCall F (G + 6 * w + 11) dim W ob
    1 g (L + 1) w ab pl ph tv (cb + 2 ^ w - 1) T tb _ b3 aenv htb harrT harr eenv venv
  rw [show G + 20 + 6 * w + 8 = G + 6 * w + 28 by omega] at l1
  rw [show G + 6 * w + 16 + 11 = G + 6 * w + 27 by omega] at l2
  rw [show G + 6 * w + 11 + 16 = G + 6 * w + 27 by omega] at l3
  refine ⟨_, la_lower dim w W bits g L ab anc pl ph rb ob ctrl tv cb G aenv eenv venv C1 C2 C3
    l1 l2 l3, ?_⟩
  have hx := fun g' z ↦ hc.word (by simp) g' z
  by_cases hG : LAGeom dim W g L ((bits + g - 1) / g) rb ob w ab anc pl ph ctrl cb ∧
      (∀ a, a < 2 ^ w → T (tv + a) < 2 ^ W) ∧ UNLTable W (w / 2) (w - w / 2) tv T tb
  · obtain ⟨G0, hTW, hTab⟩ := hG
    have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := G0
    have := Nat.two_pow_pos (w / 2)
    have := Nat.two_pow_pos (w - w / 2)
    have := Nat.two_pow_pos w
    have hM : laM w W = 2 ^ w - 1 + (W + pprM (w / 2) + pprM (w - w / 2)) := rfl
    have hinj : PosInj ob 1 g (L + 1) W := la_posInj hg hgL
    have pb := fun (i : Nat) (hi : i < W) ↦ la_pos_band G0 hi
    have hbits : 0 < bits := by
      by_contra h0
      have hb0 : bits = 0 := by omega
      have hP : (bits + g - 1) / g = 0 := by
        rw [hb0, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
      rw [hP, Nat.mul_zero] at hWP
      omega
    have UQG : UQGeom dim W ob 1 g (L + 1) w ab anc ctrl cb :=
      ⟨hW, hg, Nat.one_pos, hab, by omega, hcc, hinj,
        fun m hm j hj ↦ by have := pb m hm; omega, fun m hm j hj ↦ by have := pb m hm; omega,
        fun m hm ↦ by have := pb m hm; omega, fun m hm ↦ by have := pb m hm; omega, by omega⟩
    have RWG : RwaGeom dim bits g L rb ob := ⟨hg, hbits, hL, hro, by omega⟩
    have UG : UNLGeom dim W ob 1 g (L + 1) w (w / 2) (w - w / 2) ab
        pl ph (cb + 2 ^ w - 1) :=
      ⟨hW, by omega, by omega, by omega, hg, Nat.one_pos, hinj,
        fun m hm S hS ↦ by have := pb m hm; omega, fun m hm S hS ↦ by have := pb m hm; omega,
        fun m hm j hj ↦ by have := pb m hm; omega, fun m hm ↦ by have := pb m hm; omega,
        by omega, hlh, by omega, by omega, fun m hm ↦ by have := pb m hm; omega, by omega⟩
    have m1 := uq_rowAction F dim w W ab anc ob 1 g (L + 1) ctrl 0 tv
      cb T _ b1 harrT UQG (fun g' ↦ uq_req (F + 2 * W + 1) _ (b1.amp g') UQG) C1 r1
    have m2 := rwa_rowAction (G + 6 * w + 16) dim bits g L rb ob _ b2 RWG C2 r2
    have m3 := unl_rowAction F dim W ob 1 g (L + 1) w ab pl ph tv
      (cb + 2 ^ w - 1) T _ b3 harrT UG
      (fun g' ↦ unl_req (F + 2 * W + 1) _ ((b3.bind "i" (by simp) _).amp g') harrT harr UG hTab)
      C3 r3
    exact block_of_gapState newLA newDefs (F + 9) dim c _ laPreE (.var "cb") laHI laQE
      (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W)
      (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T) cb (cb + laM w W)
      la_binders la_assumes la_ensures (hc.get "dim" dim) (by omega) hcbd
      (fun g' _ z ↦ laPreE_value F _ (hx g' z) (wordVar c g' z) hg)
      (fun g' _ z ↦ laQE_value F _ (hx g' z) harrT (wordVar c g' z) hg)
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
      (fun g' _ z ↦ laHI_value (F + 5) _ (laBinds_sub (hx g' z)))
      (fun g' _ ↦ la_chain G0 hTW C1 C2 C3 m1 m2 m3 g')
  · exact block_of_not_req newLA newDefs (F + 9) dim c _ la_binders
      (fun g' hr ↦ hG (la_geom (F + 5) _ (hc.amp g') harrT harr hr))

/-- the `gLaRunwayAt` row's marginal action, read from the row alone -/
theorem la_rowAction (F dim w W bits g L ab anc pl ph rb ob ctrl tv cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (laBinds dim w W bits g L ab anc pl ph rb ob ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : LAGeom dim W g L ((bits + g - 1) / g) rb ob w ab anc pl ph ctrl cb)
    (hreq : ∀ g', SProp'.holds newDefs (F + 9) (ampCtx c g') newLA.requires)
    (C : BaseCom dim) (hrow : Block newLA newDefs (F + 9) c dim C) :
    MargAction C (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W)
      (restWires dim (gapWires dim cb (cb + laM w W)))
      (fun z ↦ setRegN (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T z) cb
        (cb + laM w W - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  exact margAction_of_gapBlock newLA newDefs (F + 9) dim c C laPreE (.var "cb") laHI laQE
    (laPreN ((bits + g - 1) / g) L ob w anc pl ph ctrl cb W)
    (laQN ((bits + g - 1) / g) L g rb ob w ab anc pl ph ctrl tv T) cb (cb + laM w W)
    la_binders la_assumes la_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ laPreE_value F _ (hx g' z) (wordVar c g' z) G.hg)
    (fun g' _ z ↦ laQE_value F _ (hx g' z) harrT (wordVar c g' z) G.hg)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ laHI_value (F + 5) _ (laBinds_sub (hx g' z)))
    hreq hrow

#verify_clean la_lower
#verify_clean la_parsedCall
#verify_clean la_rowAction

end FormalRV.Audit.GidneyEkera2021.FullState
