import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.ModExp.MulAddRwCall

/-!
# Parsed call and row action of `gMultiplyAddRwLoaded` with runways

This module proves the parsed call of the runway multiply-add pass `gMultiplyAddRwLoaded` and its
row from the fold's, the windows' and the unfold's rows (`mr_parsedCall`), and reads the row's
marginal action from the row alone (`mr_rowAction`).
-/

set_option autoImplicit false

/-! ## `gMultiplyAddRwLoaded` with runways: the parsed call and its row action -/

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
/-- **`gMultiplyAddRwLoaded` with runways, the parsed call and its row**, from the fold's,
the windows' and the unfold's rows. -/
theorem mr_parsedCall
    (F G dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat)
    (T tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 6 * (wE + wM) + 38) eenv
        (Circ.call "gMultiplyAddRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit pass, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize,
            GExpr.lit ctrl,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwMA newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) c dim C := by
  set sr := pb + ((m + pass) % 2) * (wb - pb) with hsr
  set tg := pb + ((m + pass + 1) % 2) * (wb - pb) with htg
  have bf : Binds (bindCtx c (faBinds dim bits g L sr ob)) (faBinds dim bits g L sr ob) := by
    simp [Binds, bindCtx, Ctx.lookupVar]
  obtain ⟨Cf, lf, rf⟩ := fa_parsedCall (G + 6 * (wE + wM) + 21) dim bits g L sr ob _ bf aenv eenv
    venv
  obtain ⟨Cu, lu, ru⟩ := ua_parsedCall (G + 6 * (wE + wM) + 18) dim bits g L sr ob _ bf aenv eenv
    venv
  have bk : ∀ s, Binds (bindCtx c (lwBinds dim wE wM W bits g L sr tg ob az eb ew m s ctrl
      (((2 * m + pass) * nW + s) * tSize) (cb + s * laM (wE + wM) W)))
      (lwBinds dim wE wM W bits g L sr tg ob az eb ew m s ctrl (((2 * m + pass) * nW + s) * tSize)
        (cb + s * laM (wE + wM) W)) := fun s ↦ by
    simp [Binds, bindCtx, Ctx.lookupVar]
  have hcall := fun s ↦ lr_parsedCall F G dim wE wM W bits g L sr tg ob az eb ew m s ctrl
    (((2 * m + pass) * nW + s) * tSize) (cb + s * laM (wE + wM) W) T tb _ (bk s) aenv hT htb
    harrT harr (("k", s) :: eenv) venv
  choose Cm hlow hrow using hcall
  refine ⟨Com.useq Cf (Com.useq ((List.range nW).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip)
    Cu), ?_, ?_⟩
  · have hseq : elabAt geGadgets aenv (G + 6 * (wE + wM) + 38) eenv
        (Circ.call "gMultiplyAddRwLoaded"
          [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g, GExpr.lit L,
            GExpr.lit pb, GExpr.lit wb, GExpr.lit ob, GExpr.lit az, GExpr.lit eb, GExpr.lit ew,
            GExpr.lit m, GExpr.lit pass, GExpr.lit nWin, GExpr.lit nW, GExpr.lit tSize,
            GExpr.lit ctrl,
            GExpr.lit cb] MapExpr.idM) =
        Circ.seq
          (elabAt geGadgets aenv (G + 6 * (wE + wM) + 21 + 15) eenv
            (Circ.call "geFoldRunways" [GExpr.lit bits, GExpr.lit g, GExpr.lit L, GExpr.lit sr,
              GExpr.lit ob] MapExpr.idM))
          (Circ.seq
            (unrollAsc (fun s ↦ elabAt geGadgets aenv (G + 6 * (wE + wM) + 34)
              (("k", 0 + s) :: eenv)
              (Circ.call "gLaRwAtLoaded"
                [GExpr.lit wE, GExpr.lit wM, GExpr.lit W, GExpr.lit bits, GExpr.lit g,
                  GExpr.lit L, GExpr.lit sr, GExpr.lit tg, GExpr.lit ob, GExpr.lit az, GExpr.lit eb,
                  GExpr.lit ew, GExpr.lit m, GExpr.lit (0 + s), GExpr.lit ctrl,
                  GExpr.lit (((2 * m + pass) * nW + (0 + s)) * tSize),
                  GExpr.lit (cb + (0 + s) * maStrN wE wM W)] MapExpr.idM)) (nW - 0))
            (elabAt geGadgets aenv (G + 6 * (wE + wM) + 18 + 17) eenv
              (Circ.call "geUnfoldRunways" [GExpr.lit bits, GExpr.lit g, GExpr.lit L,
                GExpr.lit sr, GExpr.lit ob] MapExpr.idM))) := rfl
    rw [hseq, Nat.sub_zero]
    refine toBaseCom_seq aenv venv 0 _ _ _ _ lf (toBaseCom_seq aenv venv 0 _ _ _ _ ?_ lu)
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro s
    simp only [Nat.zero_add, maStr_eq]
    exact hlow s
  have hx := fun g' z ↦ hc.word (by simp) g' z
  by_cases hG : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb ∧
      (∀ k, k < nW → ∀ a, a < 2 ^ (wE + wM) →
        T (((2 * m + pass) * nW + k) * tSize + a) < 2 ^ W) ∧
      (∀ k, k < nW →
        UNLTable W ((wE + wM) / 2) (wE + wM - (wE + wM) / 2) (((2 * m + pass) * nW + k) * tSize)
          T tb)
  · obtain ⟨G0, hTW, hTab⟩ := hG
    have LY := mrg_lay G0 m
    have Gm := mrg_rw G0 m
    have hpw : pb ≤ wb := by have := G0.hpw; omega
    have hf := fa_rowAction (G + 6 * (wE + wM) + 21) dim bits g L sr ob _ bf G0.hb Gm Cf rf
    have hu := ua_rowAction (G + 6 * (wE + wM) + 18) dim bits g L sr ob _ bf G0.hb Gm Cu ru
    have mk : ∀ k, k < nW → MargAction (Cm k)
        (lwPreN ((bits + g - 1) / g) L ob (az) (lwS wE wM) ctrl
          (cb + k * laM (wE + wM) W) (laM (wE + wM) W))
        (restWires dim (gapWires dim (cb + k * laM (wE + wM) W)
          (cb + k * laM (wE + wM) W + laM (wE + wM) W)))
        (fun z ↦ setRegN (lrQN ((bits + g - 1) / g) L g tg ob (az) (lwS wE wM) ctrl
          eb ew sr k wE wM (((2 * m + pass) * nW + k) * tSize) T z) (cb + k * laM (wE + wM) W)
          (cb + k * laM (wE + wM) W + laM (wE + wM) W - (cb + k * laM (wE + wM) W)) 0) :=
      fun k hk ↦ lr_rowAction F dim wE wM W bits g L sr tg ob az eb ew m k ctrl
        (((2 * m + pass) * nW + k) * tSize) (cb + k * laM (wE + wM) W) T _ (bk k) harrT
        (mrg_lr G0 m hk)
        (fun g' ↦ lr_req (F + 4) _ ((bk k).amp g') harrT harr (mrg_lr G0 m hk) (hTW k hk)
          (hTab k hk)) (Cm k) (hrow k)
    exact block_of_gapState rwMA newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) dim c _ mrPreE
      (.var "cb") maHI mrQE
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W))
      (mrQN T ((bits + g - 1) / g) g L pb wb ob tg sr az (lwS wE wM) ctrl (eb + ew * wE) m pass
        nW tSize wE wM) cb (cb + nW * laM (wE + wM) W)
      mr_binders mr_assumes mr_ensures (hc.get "dim" dim) (by omega) G0.hcbd
      (fun g' _ z ↦ mrPreE_value (F + 3 * ((bits + g - 1) / g - 1) + 3) _ (hx g' z)
        (wordVar c g' z) G0.hg)
      (fun g' _ z ↦ mrQE_value F _ (hx g' z) harrT (wordVar c g' z) hpw G0.hb G0.hg
        (le_of_lt G0.hgL))
      (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
      (fun g' _ z ↦ mrHI_value (F + 3 * ((bits + g - 1) / g - 1) + 7) _ (hx g' z))
      (fun g' _ ↦ mr_chain LY Cf Cu Cm hf mk hu g')
  · exact block_of_not_req rwMA newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) dim c _
      mr_binders
      (fun g' hr ↦ hG (mr_reqGeom (F + 3 * ((bits + g - 1) / g - 1) + 3) _ (hc.amp g') harrT
        harr hr))

/-- the runway `gMultiplyAddRwLoaded` row's marginal action, read from the row alone -/
theorem mr_rowAction (F dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb : Nat)
    (T : Nat → Nat) (c : Ctx)
    (hc : Binds c (mrBinds dim wE wM W bits g L pb wb ob az eb ew m pass nWin nW tSize ctrl cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (G : MRGeom dim W bits g L pb wb ob az eb ew pass nW wE wM ctrl cb)
    (hreq : ∀ g', SProp'.holds newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) (ampCtx c g')
      rwMA.requires)
    (C : BaseCom dim)
    (hrow : Block rwMA newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) c dim C) :
    MargAction C
      (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W))
      (restWires dim (gapWires dim cb (cb + nW * laM (wE + wM) W)))
      (fun z ↦ setRegN (mrQN T ((bits + g - 1) / g) g L pb wb ob
        (pb + ((m + pass + 1) % 2) * (wb - pb)) (pb + ((m + pass) % 2) * (wb - pb)) az
        (lwS wE wM) ctrl (eb + ew * wE) m pass nW tSize wE wM z) cb
        (cb + nW * laM (wE + wM) W - cb) 0) := by
  have hx := fun g' z ↦ hc.word (by simp) g' z
  have hpw : pb ≤ wb := by have := G.hpw; omega
  exact margAction_of_gapBlock rwMA newDefs (F + 3 * ((bits + g - 1) / g - 1) + 11) dim c C mrPreE
    (.var "cb") maHI mrQE
    (mrPreN ((bits + g - 1) / g) L pb wb ob az (lwS wE wM) ctrl cb (nW * laM (wE + wM) W))
    (mrQN T ((bits + g - 1) / g) g L pb wb ob (pb + ((m + pass + 1) % 2) * (wb - pb))
      (pb + ((m + pass) % 2) * (wb - pb)) az (lwS wE wM) ctrl (eb + ew * wE) m pass nW tSize
      wE wM) cb (cb + nW * laM (wE + wM) W)
    mr_binders mr_assumes mr_ensures (hc.get "dim" dim) (by omega) G.hcbd
    (fun g' _ z ↦ mrPreE_value (F + 3 * ((bits + g - 1) / g - 1) + 3) _ (hx g' z)
      (wordVar c g' z) G.hg)
    (fun g' _ z ↦ mrQE_value F _ (hx g' z) harrT (wordVar c g' z) hpw G.hb G.hg
      (le_of_lt G.hgL))
    (fun g' _ z ↦ valN_var _ _ _ _ _ ((hx g' z).get "cb" cb))
    (fun g' _ z ↦ mrHI_value (F + 3 * ((bits + g - 1) / g - 1) + 7) _ (hx g' z))
    hreq hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.mr_parsedCall
