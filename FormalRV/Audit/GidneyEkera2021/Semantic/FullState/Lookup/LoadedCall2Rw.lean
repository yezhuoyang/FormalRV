import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedCallRw
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LoadedRow
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.LookupAddCall
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Preparation.CopyWindow

/-!
# Parsed call and row action of `gLaRwAtLoaded` with a folded source

This module proves the parsed call of `gLaRwAtLoaded` with a folded source register from its five
calls' rows (`lr_parsedCall`) and reads the row's marginal action from the row alone
(`lr_rowAction`).
-/

set_option autoImplicit false

/-! ## `gLaRwAtLoaded` with a folded source: the parsed call and its row action -/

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
  FormalRV.Audit.SharedGadgets.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

/-- **`gLaRwAtLoaded` with a folded source, the parsed call and its row**, from its five
calls' rows. -/
theorem lr_parsedCall (F G dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb)) (aenv : ArrEnv)
    (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6 * (wE + wM) + 34) eenv
        (Circ.call "gLaRwAtLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit sb, GExpr.lit tg, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit k, GExpr.lit ctrl, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwLA newDefs (F + 8) c dim C := by
  set zb := az with hzb
  have b1 : Binds (bindCtx c (cwBinds dim wE eb ew zb)) (cwBinds dim wE eb ew zb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b2 : Binds (bindCtx c (cfBinds dim bits g L sb wM k (zb + wE)))
      (cfBinds dim bits g L sb wM k (zb + wE)) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have b3 : Binds (bindCtx c (laBinds dim (wE + wM) W bits g L zb (zb + (wE + wM))
      (zb + 2 * (wE + wM)) (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg ob ctrl tv cb))
      (laBinds dim (wE + wM) W bits g L zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
        (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg ob ctrl tv cb) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨C1, l1, r1⟩ := (cw_parsedCall F (G + 6 * (wE + wM) + 29) dim wE eb ew zb _ b1 aenv eenv
      venv)
  obtain ⟨C2, l2, r2⟩ := cf_parsedCall (G + 6 * (wE + wM) + 26) dim bits g L sb wM k (zb + wE) _
    b2 aenv eenv venv
  obtain ⟨C3, l3, r3⟩ := (la_parsedCall F G dim (wE + wM) W bits g L zb (zb + (wE + wM)) (zb + 2 *
      (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg ob ctrl tv cb T tb _ b3 aenv hT htb harrT harr
      eenv venv)
  obtain ⟨C4, l4, r4⟩ := cf_parsedCall (G + 6 * (wE + wM) + 24) dim bits g L sb wM k (zb + wE) _
    b2 aenv eenv venv
  obtain ⟨C5, l5, r5⟩ := (cw_parsedCall F (G + 6 * (wE + wM) + 26) dim wE eb ew zb _ b1 aenv eenv
      venv)
  refine ⟨Com.useq C1 (Com.useq C2 (Com.useq C3 (Com.useq C4 C5))), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (G + 6 * (wE + wM) + 34) eenv
        (Circ.call "gLaRwAtLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit sb, GExpr.lit tg, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit k, GExpr.lit ctrl, GExpr.lit tv, GExpr.lit cb] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (G + 6 * (wE + wM) + 29 + 3) eenv
            (Circ.call "copyWindowTo" [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew, GExpr.lit zb]
              MapExpr.idM))
          (Circ.seq
            (elabAt geGadgets aenv (G + 6 * (wE + wM) + 26 + 5) eenv
              (Circ.call "geCopyFoldedWindow" [GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                GExpr.lit sb, GExpr.lit wM, GExpr.lit k, GExpr.lit (zb + wE)] MapExpr.idM))
            (Circ.seq
              (elabAt geGadgets aenv (G + 6 * (wE + wM) + 30) eenv
                (Circ.call "gLaRunwayAt"
                  [GExpr.lit (wE + wM), GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                    GExpr.lit zb, GExpr.lit (zb + (wE + wM)), GExpr.lit (zb + 2 * (wE + wM)),
                    GExpr.lit (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)), GExpr.lit tg,
                    GExpr.lit ob, GExpr.lit ctrl, GExpr.lit tv, GExpr.lit cb] MapExpr.idM))
              (Circ.seq
                (elabAt geGadgets aenv (G + 6 * (wE + wM) + 24 + 5) eenv
                  (Circ.call "geCopyFoldedWindow" [GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                    GExpr.lit sb, GExpr.lit wM, GExpr.lit k, GExpr.lit (zb + wE)] MapExpr.idM))
                (elabAt geGadgets aenv (G + 6 * (wE + wM) + 26 + 3) eenv
                  (Circ.call "copyWindowTo" [GExpr.lit wE, GExpr.lit eb, GExpr.lit ew,
                    GExpr.lit zb] MapExpr.idM))))) := rfl
    rw [hseq]
    exact toBaseCom_seq aenv venv 0 _ _ _ _ l1 (toBaseCom_seq aenv venv 0 _ _ _ _ l2
      (toBaseCom_seq aenv venv 0 _ _ _ _ l3 (toBaseCom_seq aenv venv 0 _ _ _ _ l4 l5)))
  have hx := fun g' z ↦ hc.word (by simp) g' z
  by_cases hG : LRGeom dim W bits g L sb tg ob az eb ew k ctrl cb wE wM ∧
      (∀ a, a < 2 ^ (wE + wM) → T (tv + a) < 2 ^ W) ∧
      UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) tv T tb
  · obtain ⟨G0, hTW, hTab⟩ := hG
    have LY := lr_lay G0
    have ⟨hwE, hwM, GA, hze, hec, hso, hst⟩ := LY
    have ⟨hg, hL, hw, hW, hgL, hWP, hro, hoa, hab, hap, hlh, hhc, hcc, hcbd⟩ := GA
    have hS : lwS wE wM = 2 * (wE + wM) + 2 ^ ((wE + wM) / 2) + 2 ^ (wE + wM - (wE + wM) / 2) :=
      rfl
    have := Nat.two_pow_pos ((wE + wM) / 2)
    have := Nat.two_pow_pos (wE + wM - (wE + wM) / 2)
    have hM : laM (wE + wM) W = 2 ^ (wE + wM) - 1 + (W + pprM ((wE + wM) / 2) +
      pprM (wE + wM - (wE + wM) / 2)) := rfl
    have CG1 : CWGeom dim wE eb ew zb :=
      ⟨hwE, fun i hi i2 hi2 ↦ by omega, by omega, by omega⟩
    have CFG : CFGeom dim bits g L sb wM (zb + wE) :=
      ⟨G0.hb, hg, hgL, hwM, by have := G0.hso; have := G0.hoz; omega, by omega⟩
    have m1 := cw_rowAction F dim wE eb ew zb _ b1 CG1 C1 r1
    have m2 := cf_rowAction (G + 6 * (wE + wM) + 26) dim bits g L sb wM k (zb + wE) _ b2 CFG C2 r2
    have m3 := la_rowAction F dim (wE + wM) W bits g L zb (zb + (wE + wM)) (zb + 2 * (wE + wM))
      (zb + 2 * (wE + wM) + 2 ^ ((wE + wM) / 2)) tg ob ctrl tv cb T _ b3 harrT GA
      (fun g' ↦ la_req (F + 5) _ (b3.amp g') harrT harr GA hTW hTab) C3
      r3
    have m4 := cf_rowAction (G + 6 * (wE + wM) + 24) dim bits g L sb wM k (zb + wE) _ b2 CFG C4 r4
    have m5 := cw_rowAction F dim wE eb ew zb _ b1 CG1 C5 r5
    exact block_of_gapState rwLA newDefs (F + 8) dim c _ lwPreE (.var "cb") lwHI lrQE
      (lwPreN ((bits + g - 1) / g) L ob zb (lwS wE wM) ctrl cb (laM (wE + wM) W))
      (lrQN ((bits + g - 1) / g) L g tg ob zb (lwS wE wM) ctrl eb ew sb k wE wM tv T) cb
      (cb + laM (wE + wM) W)
      lr_binders lr_assumes lr_ensures (hc.get "dim" dim) (by omega) hcbd
      (fun g' _ z ↦ lwPreE_value (F + 1) _ (hx g' z) (wordVar c g' z) hg)
      (fun g' _ z ↦ lrQE_value F _ (hx g' z) harrT (wordVar c g' z) G0.hb hg)
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
      (fun g' _ z ↦ lwHI_value (F + 4) _ (hx g' z))
      (fun g' _ ↦ lr_chain LY C1 C2 C3 C4 C5 m1 m2 m3 m4 m5 g')
  · exact block_of_not_req rwLA newDefs (F + 8) dim c _ lr_binders
      (fun g' hr ↦ hG (lr_geom (F + 4) _ (hc.amp g') harrT harr hr))

/-- the `gLaRwAtLoaded` row's marginal action, read from the row alone -/
theorem lr_rowAction (F dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb : Nat)
    (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (lwBinds dim wE wM W bits g L sb tg ob az eb ew m k ctrl tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : LRGeom dim W bits g L sb tg ob az eb ew k ctrl cb wE wM)
    (hreq : ∀ g', SProp'.holds newDefs (F + 8) (ampCtx c g') rwLA.requires)
    (C : BaseCom dim) (hrow : Block rwLA newDefs (F + 8) c dim C) :
    MargAction C (lwPreN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl cb (laM (wE + wM) W))
      (restWires dim (gapWires dim cb (cb + laM (wE + wM) W)))
      (fun z ↦ setRegN (lrQN ((bits + g - 1) / g) L g tg ob az (lwS wE wM) ctrl
        eb ew sb k wE wM tv T z) cb (cb + laM (wE + wM) W - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  exact margAction_of_gapBlock rwLA newDefs (F + 8) dim c C lwPreE (.var "cb") lwHI lrQE
    (lwPreN ((bits + g - 1) / g) L ob az (lwS wE wM) ctrl cb (laM (wE + wM) W))
    (lrQN ((bits + g - 1) / g) L g tg ob az (lwS wE wM) ctrl eb ew sb k wE wM tv T)
    cb (cb + laM (wE + wM) W)
    lr_binders lr_assumes lr_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ lwPreE_value (F + 1) _ (hx g' z) (wordVar c g' z) G.hg)
    (fun g' _ z ↦ lrQE_value F _ (hx g' z) harrT (wordVar c g' z) G.hb G.hg)
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ lwHI_value (F + 4) _ (hx g' z))
    hreq hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.lr_parsedCall
