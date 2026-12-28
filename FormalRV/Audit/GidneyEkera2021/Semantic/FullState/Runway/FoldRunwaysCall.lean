import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Runway.FoldRunwaysRow
import FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.FoldRunwaysCall

/-!
# Parsed calls of `geFoldRunways` and `geUnfoldRunways`

This module states the parsed rows of `geFoldRunways` and `geUnfoldRunways` (`foldP`, `foldQ`, with
their binders, assumes and ensures) and their `requires` (`fa_geom`, `fa_req`). It proves each
loop's parsed call from its per-runway rows: `fa_parsedCall` from the `geFoldOne` rows and
`ua_parsedCall` from the `geUnfoldOne` rows, with the actions `fa_rowAction` and `ua_rowAction`.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Semantic.FullState.Runway.FoldRunwaysCall`.
-/

set_option autoImplicit false

/-! ## `geFoldRunways` / `geUnfoldRunways` from their per-runway rows only -/

namespace FormalRV.Audit.GidneyEkera2021.Runway

open FormalRV.Audit.Shared.Runway FormalRV.Audit.SharedGadgets.Runway
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt unrollAsc unrollDown)
open FormalRV.QParamSpec.GenvCongr FormalRV.QParamSpec.DefCongr
open FormalRV.Audit.GidneyEkera2021.FullState FormalRV.Audit.Shared.WordContract
  FormalRV.Audit.SharedGadgets.WordContract

open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets)
/-! ### The parsed rows -/

/-- the carry cells and the fold scratch at `outBase` cleared -/
def foldP : SExpr :=
  .app "setReg" [.app "setReg" [.var "z", (SExpr.var "R").add (pieceCountE.mul (.var "pieceLen")),
    pieceCountE, .lit 0], .var "outBase", ((SExpr.var "pieceLen").sub (.var "gSep")).add (.lit 2),
    .lit 0]

def foldQ : SExpr :=
  .app "rwFolded" [.var "bits", .var "gSep", .var "pieceLen", .var "R", foldP]

theorem fa_binders : rwFoldAll.binders = [("α", none)] := rfl
theorem fa_assumes : rwFoldAll.assumes = some { ket := fullKet foldP } := rfl
theorem fa_ensures : rwFoldAll.ensures = some { ket := fullKet foldQ } := rfl
theorem ua_binders : rwUnfoldAll.binders = [("α", none)] := rfl
theorem ua_assumes : rwUnfoldAll.assumes = some { ket := fullKet foldQ } := rfl
theorem ua_ensures : rwUnfoldAll.ensures = some { ket := fullKet foldP } := rfl
theorem ua_requires : rwUnfoldAll.requires = rwFoldAll.requires := rfl

abbrev faBinds (dim bits G L R ob : Nat) : List (String × Nat) :=
  [("dim", dim), ("bits", bits), ("gSep", G), ("pieceLen", L), ("R", R), ("outBase", ob)]

theorem faLk_of {c : Ctx} {dim bits G L R ob : Nat} (hc : Binds c (faBinds dim bits G L R ob)) :
    FaLk c bits G L R ob :=
  ⟨hc.get "bits" bits, hc.get "gSep" G, hc.get "pieceLen" L, hc.get "R" R, hc.get "outBase" ob⟩

theorem faLk_w {c : Ctx} {dim bits G L R ob : Nat} (hc : Binds c (faBinds dim bits G L R ob))
    (g : Nat → ℂ) (z : Nat) : FaLk ((ampCtx c g).withVar "z" (z : ℂ)) bits G L R ob :=
  faLk_of (hc.word (by simp) g z)

theorem foldP_value (F : Nat) {cc : Ctx} {bits G L R ob z : Nat} (h : FaLk cc bits G L R ob)
    (hg : 0 < G) (hGL : G ≤ L) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 4) cc foldP = (clrFoldN G L ((bits + G - 1) / G) R ob z : ℂ) := by
  have hpc : SExpr.evalF newDefs (F + 2) cc pieceCountE = (((bits + G - 1) / G : Nat) : ℂ) :=
    pieceCount_value newDefs new_pieceCount_lookup new_ceilDiv_lookup F cc _ _ bits G
      (valN_var _ _ _ _ _ h.bits) (valN_var _ _ _ _ _ h.gSep) hg
  exact setReg_value newDefs new_setReg_lookup (F + 3) cc _ _ _ _ _ ob (L - G + 2) 0
    (setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ z _ _ 0 (valN_var _ _ _ _ _ hz)
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.R)
        (evalF_mul_nat _ _ _ _ _ _ _ hpc (valN_var _ _ _ _ _ h.pieceLen))) hpc
        (evalF_lit_any _ _ _ _))
    (valN_var _ _ _ _ _ h.out)
    (evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.pieceLen)
      (valN_var _ _ _ _ _ h.gSep) hGL) (evalF_lit_any _ _ _ _))
    (evalF_lit_any _ _ _ _)

theorem foldQ_value (F : Nat) {cc : Ctx} {bits G L R ob z : Nat} (h : FaLk cc bits G L R ob)
    (hb : 0 < bits) (hg : 0 < G) (hGL : G ≤ L) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) cc foldQ =
      (rwFoldN G L R ((bits + G - 1) / G) ((bits + G - 1) / G - 1)
        (clrFoldN G L ((bits + G - 1) / G) R ob z) : ℂ) :=
  rwFolded_value F cc _ _ _ _ _ bits G L R _ hb hg hGL (valN_var _ _ _ _ _ h.bits)
    (valN_var _ _ _ _ _ h.gSep) (valN_var _ _ _ _ _ h.pieceLen) (valN_var _ _ _ _ _ h.R)
    (by
      rw [show F + 3 * ((bits + G - 1) / G - 1) + 6 = (F + 3 * ((bits + G - 1) / G - 1) + 2) + 4
        by ring]
      exact foldP_value _ h hg hGL hz)

/-- `outBase + pieceLen - gSep + 2`, read left to right -/
theorem scratchEnd_value (F : Nat) {cc : Ctx} {bits G L R ob : Nat} (h : FaLk cc bits G L R ob)
    (hGL : G ≤ L) :
    SExpr.evalF newDefs F cc ((((SExpr.var "outBase").add (.var "pieceLen")).sub
      (.var "gSep")).add (.lit 2)) = ((ob + L - G + 2 : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ h.out) (valN_var _ _ _ _ _ h.pieceLen)) (valN_var _ _ _ _ _ h.gSep)
    (by omega)) (evalF_lit_any _ _ _ _)

theorem fa_geom (F : Nat) (c : Ctx) {dim bits G L R ob : Nat}
    (hc : Binds c (faBinds dim bits G L R ob))
    (hr : SProp'.holds newDefs (F + 3) c rwFoldAll.requires) :
    0 < bits ∧ RwGeom dim ((bits + G - 1) / G) G L R ob := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hr
  have h := faLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c s x hs
  have hG := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.gSep _) h1
  have hGL := lt_of_holds _ _ _ _ _ _ _ (v _ _ h.gSep _) (v _ _ h.pieceLen _) h2
  have hfit := le_of_holds _ _ _ _ _ _ _ (scratchEnd_value _ h (le_of_lt hGL))
    (v _ _ (hc.get "dim" dim) _) h5
  refine ⟨lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.bits _) h0, ?_⟩
  exact ⟨hG, hGL,
    lt_of_holds _ _ _ _ _ _ _ (v _ _ h.pieceLen _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.gSep _)) h3,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.R _)
      (slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits G L (v _ _ h.bits _) (v _ _ h.gSep _)
        (v _ _ h.pieceLen _) hG)) (v _ _ h.out _) h4, by omega⟩

theorem fa_req (F : Nat) (c : Ctx) {dim bits G L R ob : Nat}
    (hc : Binds c (faBinds dim bits G L R ob)) (hb : 0 < bits)
    (Gm : RwGeom dim ((bits + G - 1) / G) G L R ob) :
    SProp'.holds newDefs (F + 3) c rwFoldAll.requires := by
  have h := faLk_of hc
  have v := fun (s : String) (x : Nat) (hs : c.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c s x hs
  have hGL := Gm.hGL; have hfit := Gm.hfit
  exact ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.bits _) hb, holds_lt _ _ _ _ _ _ _
      (evalF_lit_any _ _ _ _) (v _ _ h.gSep _) Gm.hG,
    holds_lt _ _ _ _ _ _ _ (v _ _ h.gSep _) (v _ _ h.pieceLen _) Gm.hGL,
    holds_lt _ _ _ _ _ _ _ (v _ _ h.pieceLen _)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ h.gSep _)) Gm.hL2,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ h.R _)
      (slotWidth_value newDefs "regWidth" new_regWidth_lookup new_pieceCount_lookup
        new_ceilDiv_lookup F c _ _ _ bits G L (v _ _ h.bits _) (v _ _ h.gSep _)
        (v _ _ h.pieceLen _) Gm.hG)) (v _ _ h.out _) Gm.hro,
    holds_le _ _ _ _ _ _ _ (scratchEnd_value _ h (le_of_lt hGL))
      (v _ _ (hc.get "dim" dim) _) (by omega)⟩

/-! ### The loops' calls -/

theorem trip_binds (c : Ctx) (dim P G L R ob k : Nat) :
    Binds (bindCtx c (foldBinds dim (L - G) (R + k * L + G) (R + (k + 1) * L) (R + P * L + k)
      ob)) (foldBinds dim (L - G) (R + k * L + G) (R + (k + 1) * L) (R + P * L + k) ob) := by
  simp [Binds, bindCtx, Ctx.lookupVar]

/-- **`geFoldRunways` from its `geFoldOne` rows.** -/
theorem fa_parsedCall (F dim bits G L R ob : Nat) (c : Ctx)
    (hc : Binds c (faBinds dim bits G L R ob)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 15) env
        (Circ.call "geFoldRunways" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
          GExpr.lit ob]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwFoldAll newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) c dim C := by
  set P := (bits + G - 1) / G with hP
  have hcall := fun k ↦ fold_parsedCall F dim (L - G) (R + k * L + G) (R + (k + 1) * L)
    (R + P * L + k) ob _ (trip_binds c dim P G L R ob k)
    aenv (("p", k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range (P - 1)).foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 15) env
        (Circ.call "geFoldRunways" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
          GExpr.lit ob]
          MapExpr.idM) =
        unrollAsc (fun s ↦ elabAt geGadgets aenv (F + 13) (("p", 0 + s) :: env)
          (Circ.call "geFoldOne" [GExpr.lit (L - G), GExpr.lit (R + (0 + s) * L + G),
            GExpr.lit (R + (0 + s + 1) * L), GExpr.lit (R + P * L + (0 + s)),
            GExpr.lit ob] MapExpr.idM)) (P - 1 - 0) := rfl
    rw [hunroll, Nat.sub_zero]
    apply toBaseCom_unrollAsc aenv dim venv 0 _ Cm
    intro s
    simp only [Nat.zero_add]
    exact hlow s
  · apply block_of_pairActionR rwFoldAll newDefs (F + 3 * (P - 1) + 7) dim c _ foldP _
      (fun z ↦ clrFoldN G L P R ob z)
      (fun z ↦ word dim (rwFoldN G L R P (P - 1) (clrFoldN G L P R ob z)))
      fa_binders fa_assumes fa_ensures (hc.get "dim" dim)
      (fun g hr z ↦ by
        obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) hr
        exact foldP_value (F + 3 * (P - 1) + 3) (faLk_w hc g z) Gm.hG (le_of_lt Gm.hGL)
          (wordVar c g z))
      (fun g hr ↦ by
        obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) hr
        exact fullKet_out1 newDefs _ dim c foldQ _ (hc.get "dim" dim) g (fun z ↦
          foldQ_value F (faLk_w hc g z) hbb Gm.hG (le_of_lt Gm.hGL) (wordVar c g z)))
      (fun g _ ↦ fullKet_wires newDefs _ dim _ foldQ (hc.get "dim" dim))
    intro g hreq
    obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) hreq
    exact fold_loop Gm Cm (fun k hk ↦ fold_rowAction F dim _ _ _ _ _ _
      (trip_binds c dim P G L R ob k) (fold_geom_at Gm hk) (Cm k) (hrow k))

/-- the `geFoldRunways` row's action, read from the row alone -/
theorem fa_rowAction (F dim bits G L R ob : Nat) (c : Ctx)
    (hc : Binds c (faBinds dim bits G L R ob))
    (hbb : 0 < bits) (Gm : RwGeom dim ((bits + G - 1) / G) G L R ob) (C : BaseCom dim)
    (hrow : Block rwFoldAll newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) c dim C) :
    PairAction C (fun z ↦ clrFoldN G L ((bits + G - 1) / G) R ob z)
      (fun z ↦ word dim (rwFoldN G L R ((bits + G - 1) / G) ((bits + G - 1) / G - 1)
        (clrFoldN G L ((bits + G - 1) / G) R ob z))) :=
  pairAction_of_blockR rwFoldAll newDefs _ dim c C foldP _ _ _ fa_binders fa_assumes fa_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ foldP_value _ (faLk_w hc g z) Gm.hG (le_of_lt Gm.hGL)
          (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs _ dim c foldQ _ (hc.get "dim" dim) g (fun z ↦
      foldQ_value F (faLk_w hc g z) hbb Gm.hG (le_of_lt Gm.hGL) (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs _ dim _ foldQ (hc.get "dim" dim))
    (fun g ↦ fa_req _ _ (hc.amp g) hbb Gm) hrow

/-- **`geUnfoldRunways` from its `geUnfoldOne` rows.** -/
theorem ua_parsedCall (F dim bits G L R ob : Nat) (c : Ctx)
    (hc : Binds c (faBinds dim bits G L R ob)) (aenv : ArrEnv) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (F + 17) env
        (Circ.call "geUnfoldRunways" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
          GExpr.lit ob]
          MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block rwUnfoldAll newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) c dim C := by
  set P := (bits + G - 1) / G with hP
  have hcall := fun k ↦ unfold_parsedCall F dim (L - G) (R + k * L + G) (R + (k + 1) * L)
    (R + P * L + k) ob _ (trip_binds c dim P G L R ob k)
    aenv (("p", k) :: env) venv
  choose Cm hlow hrow using hcall
  refine ⟨(List.range (P - 1)).reverse.foldl (fun a k ↦ Com.useq a (Cm k)) Com.cskip, ?_, ?_⟩
  · have hunroll : elabAt geGadgets aenv (F + 17) env
        (Circ.call "geUnfoldRunways" [GExpr.lit bits, GExpr.lit G, GExpr.lit L, GExpr.lit R,
          GExpr.lit ob]
          MapExpr.idM) =
        unrollDown (fun s ↦ elabAt geGadgets aenv (F + 15) (("p", s) :: env)
          (Circ.call "geUnfoldOne" [GExpr.lit (L - G), GExpr.lit (R + s * L + G),
            GExpr.lit (R + (s + 1) * L), GExpr.lit (R + P * L + s),
            GExpr.lit ob] MapExpr.idM)) (P - 1) := rfl
    rw [hunroll]
    exact toBaseCom_downFrom aenv venv 0 _ Cm hlow (P - 1) _ Com.cskip rfl
  · apply block_of_pairActionR rwUnfoldAll newDefs (F + 3 * (P - 1) + 7) dim c _ foldQ _
      (fun z ↦ rwFoldN G L R P (P - 1) (clrFoldN G L P R ob z))
      (fun z ↦ word dim (clrFoldN G L P R ob z))
      ua_binders ua_assumes ua_ensures (hc.get "dim" dim)
      (fun g hr z ↦ by
        obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) (ua_requires ▸ hr)
        exact foldQ_value F (faLk_w hc g z) hbb Gm.hG (le_of_lt Gm.hGL) (wordVar c g z))
      (fun g hr ↦ by
        obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) (ua_requires ▸ hr)
        exact fullKet_out1 newDefs _ dim c foldP _ (hc.get "dim" dim) g (fun z ↦
          foldP_value (F + 3 * (P - 1) + 3) (faLk_w hc g z) Gm.hG (le_of_lt Gm.hGL)
          (wordVar c g z)))
      (fun g _ ↦ fullKet_wires newDefs _ dim _ foldP (hc.get "dim" dim))
    intro g hreq
    obtain ⟨hbb, Gm⟩ := fa_geom (F + 3 * (P - 1) + 4) _ (hc.amp g) (ua_requires ▸ hreq)
    exact unfold_loop Gm Cm (fun k hk ↦ unfold_rowAction F dim _ _ _ _ _ _
      (trip_binds c dim P G L R ob k) (fold_geom_at Gm hk) (Cm k) (hrow k))

/-- the `geUnfoldRunways` row's action, read from the row alone -/
theorem ua_rowAction (F dim bits G L R ob : Nat) (c : Ctx)
    (hc : Binds c (faBinds dim bits G L R ob))
    (hbb : 0 < bits) (Gm : RwGeom dim ((bits + G - 1) / G) G L R ob) (C : BaseCom dim)
    (hrow : Block rwUnfoldAll newDefs (F + 3 * ((bits + G - 1) / G - 1) + 7) c dim C) :
    PairAction C (fun z ↦ rwFoldN G L R ((bits + G - 1) / G) ((bits + G - 1) / G - 1)
        (clrFoldN G L ((bits + G - 1) / G) R ob z))
      (fun z ↦ word dim (clrFoldN G L ((bits + G - 1) / G) R ob z)) :=
  pairAction_of_blockR rwUnfoldAll newDefs _ dim c C foldQ _ _ _ ua_binders ua_assumes ua_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ foldQ_value F (faLk_w hc g z) hbb Gm.hG (le_of_lt Gm.hGL) (wordVar c g z))
    (fun g _ ↦ fullKet_out1 newDefs _ dim c foldP _ (hc.get "dim" dim) g (fun z ↦
      foldP_value _ (faLk_w hc g z) Gm.hG (le_of_lt Gm.hGL)
          (wordVar c g z)))
    (fun g _ ↦ fullKet_wires newDefs _ dim _ foldP (hc.get "dim" dim))
    (fun g ↦ by rw [ua_requires]; exact fa_req _ _ (hc.amp g) hbb Gm) hrow

end FormalRV.Audit.GidneyEkera2021.Runway

#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.fa_parsedCall
#verify_clean FormalRV.Audit.GidneyEkera2021.Runway.ua_parsedCall
