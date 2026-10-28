import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.LoadedAddColumn

/-!
# Runway resource column: one multiplication pass with folded runways

This module proves the runway resource column of `gMultiplyAddRwLoaded`
(`gMultiplyAddRwLoaded_rw_R_count_parsed_holds`): one pass folds the source's runways, runs the unchanged
window loop over the loaded lookup-addition with a folded window, and unfolds (`maRwCost`). Its `toffoli`
line adds `toffFoldPair` and its `clifford` line `cliffFoldPair`; `maSum_value` evaluates the per-window
`clifford` sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: one multiplication pass with folded runways

The `gMultiplyAddRwLoaded` folds the source's runways, runs the unchanged window loop
(now over the loaded lookup-addition with a folded window) and unfolds. Its `toffoli` line adds
`toffFoldPair`, its `clifford` line `cliffFoldPair`. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq cost_unrollAsc_sum)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN
  maBody maStride)
open GEWordContract

qparmspec_def rsMA from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gMultiplyAddRwLoaded"

/-- the source register of pass `pass` of multiplication `m` -/
abbrev maSrc (PB WB M PASS : GExpr) : GExpr := .add PB (.mul (.mod (.add M PASS) (.lit 2)) (.sub WB
    PB))

abbrev maRwBody (WE WM WW BITS GS PL PB WB OB AZ EB EW M PASS NWM TSZ CT CB : GExpr) : Circ :=
  Circ.seq (Circ.call "geFoldRunways" [BITS, GS, PL, maSrc PB WB M PASS, OB]
      (MapExpr.gen (.var "#i")))
    (Circ.seq (maBody WE WM WW BITS GS PL PB WB OB AZ EB EW M PASS NWM TSZ CT CB)
      (Circ.call "geUnfoldRunways" [BITS, GS, PL, maSrc PB WB M PASS, OB]
        (MapExpr.gen (.var "#i"))))

theorem gMultiplyAddRwLoaded_rw_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "gMultiplyAddRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "outBase", "addrZone", "eBase", "eWin", "m", "pass", "numWin", "numWinMul",
                    "tSize", "ctrl", "cb"]
      ∧ d.body = maRwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
          (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "outBase") (.var "addrZone")
          (.var "eBase")
          (.var "eWin") (.var "m") (.var "pass") (.var "numWinMul") (.var "tSize") (.var "ctrl")
          (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- the window loop's cost -/
def laSumCost (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  { t := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).t,
    toff := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).toff,
    cliff := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).cliff,
    rot := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).rot,
    meas := ∑ k ∈ Finset.range nwm,
      (laRwCost we wm Wv b g p k (((2 * mv + passv) * nwm + k) * tsz) tT).meas }

/-- one pass: fold, the window loop, unfold -/
def maRwCost (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  foldAllCost ((b + g - 1) / g) g p + (laSumCost we wm Wv b g p mv passv nwm tsz tT +
    unfoldAllCost ((b + g - 1) / g) g p)

set_option maxHeartbeats 2000000 in
theorem gMultiplyAddRwLoaded_rw_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE obE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (tT : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ weE.eval eenv aenv + wmE.eval eenv aenv) :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 28)
        eenv
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
           cbE] m)).costN? 0 lenv aenv
      = some (maRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
          (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv)
          (passE.eval eenv aenv) (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplyAddRwLoaded_rw_defines
  set we := weE.eval eenv aenv
  set wm := wmE.eval eenv aenv
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
        cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = maRwBody (.lit we) (.lit wm) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv))
          (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
          (.lit (passE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
          (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (we + wm) with hW6
  show (elabAt ResourceProof.geGadgets aenv (f + W6 + 27 + 1) eenv
    (Circ.call "gMultiplyAddRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
       cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + W6 + 27) eenv hfind
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE, cbE]
      hm, hsub, show f + W6 + 27 = f + W6 + 26 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + W6 + 26 = f + W6 + 25 + 1 from rfl, FormalRV.QParam.elab_seq,
    show f + W6 + 25 = f + W6 + 24 + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hfold := geFoldRunways_elab_cost (aenv := aenv) eenv lenv (f + W6 + 11)
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (maSrc (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
      (.lit (passE.eval eenv aenv))) (.lit (obE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl
  have hunfold := geUnfoldRunways_elab_cost (aenv := aenv) eenv lenv (f + W6 + 9)
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (maSrc (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
      (.lit (passE.eval eenv aenv))) (.lit (obE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl
  have hloop := cost_unrollAsc_sum lenv aenv 0
    (fun k ↦ laRwCost we wm (WE.eval eenv aenv) (bE.eval eenv aenv) (gE.eval eenv aenv)
      (pE.eval eenv aenv) k
      (((2 * mE.eval eenv aenv + passE.eval eenv aenv) * nwmE.eval eenv aenv + k)
        * tszE.eval eenv aenv) tT)
    (g := fun k ↦ elabAt ResourceProof.geGadgets aenv (f + W6 + 24)
      (("k", (GExpr.lit 0).eval eenv aenv + k) :: eenv)
      (Circ.call "gLaRwAtLoaded"
        [.lit we, .lit wm, .lit (WE.eval eenv aenv), .lit (bE.eval eenv aenv),
         .lit (gE.eval eenv aenv), .lit (pE.eval eenv aenv),
         .add (.lit (pbE.eval eenv aenv)) (.mul (.mod (.add (.lit (mE.eval eenv aenv))
           (.lit (passE.eval eenv aenv))) (.lit 2)) (.sub (.lit (wbE.eval eenv aenv))
             (.lit (pbE.eval eenv aenv)))),
         .add (.lit (pbE.eval eenv aenv)) (.mul (.mod (.add (.add (.lit (mE.eval eenv aenv))
           (.lit (passE.eval eenv aenv))) (.lit 1)) (.lit 2)) (.sub (.lit (wbE.eval eenv aenv))
             (.lit (pbE.eval eenv aenv)))),
         .lit (obE.eval eenv aenv), .lit (azE.eval eenv aenv), .lit (ebE.eval eenv aenv),
         .lit (ewE.eval eenv aenv),
         .lit (mE.eval eenv aenv), .var "k", .lit (ctE.eval eenv aenv),
         .mul (.add (.mul (.add (.mul (.lit 2) (.lit (mE.eval eenv aenv)))
           (.lit (passE.eval eenv aenv))) (.lit (nwmE.eval eenv aenv))) (.var "k"))
           (.lit (tszE.eval eenv aenv)),
         .add (.lit (cbE.eval eenv aenv)) (.mul (.var "k") (maStride (.lit we) (.lit wm)
           (.lit (WE.eval eenv aenv))))]
        (MapExpr.gen (.var "#i"))))
    (fun k ↦ by
      have h := gLaRwAtLoaded_rw_elab_cost (aenv := aenv)
        (("k", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
        (.lit we) (.lit wm) (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
        (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
        (.add (.lit (pbE.eval eenv aenv)) (.mul (.mod (.add (.lit (mE.eval eenv aenv))
          (.lit (passE.eval eenv aenv))) (.lit 2)) (.sub (.lit (wbE.eval eenv aenv))
            (.lit (pbE.eval eenv aenv)))))
        (.add (.lit (pbE.eval eenv aenv)) (.mul (.mod (.add (.add (.lit (mE.eval eenv aenv))
          (.lit (passE.eval eenv aenv))) (.lit 1)) (.lit 2)) (.sub (.lit (wbE.eval eenv aenv))
            (.lit (pbE.eval eenv aenv)))))
        (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv))
        (.lit (ewE.eval eenv aenv))
        (.lit (mE.eval eenv aenv)) (.var "k") (.lit (ctE.eval eenv aenv))
        (.mul (.add (.mul (.add (.mul (.lit 2) (.lit (mE.eval eenv aenv)))
          (.lit (passE.eval eenv aenv))) (.lit (nwmE.eval eenv aenv))) (.var "k"))
          (.lit (tszE.eval eenv aenv)))
        (.add (.lit (cbE.eval eenv aenv)) (.mul (.var "k") (maStride (.lit we) (.lit wm)
          (.lit (WE.eval eenv aenv)))))
        (MapExpr.gen (.var "#i")) rfl tT hTT (by simpa [nexpr_eval] using hw2)
      simp only [nexpr_eval] at h
      simpa [nexpr_eval, hW6] using h)
    ((GExpr.lit (nwmE.eval eenv aenv)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
  refine Eq.trans (cost_seq hfold (cost_seq hloop hunfold)) ?_
  simp only [nexpr_eval, maRwCost, laSumCost, Nat.sub_zero]

/-! ### The per-window `clifford` sum and the fold-pair defines, evaluated -/

/-- the per-window `clifford` term, as the source writes it; `ps` names the pass -/
def maCellE (ps : String) : SExpr :=
  .add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.min (.var "wMul")
      (.sub (.app "vwWidth" [.var "bits", .var "gSep", .var "pieceLen"])
        (.mul (.var "k") (.var "wMul"))))))
    (.app "cliffLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
      .var "pieceLen", .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var ps))
        (.var "numWinMul")) (.var "k")) (.var "tSize")])

/-- its value, summed over the windows -/
def maCliffN (we wm Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range nwm, (2 * we + 2 * min wm (vwWidthN ((b + g - 1) / g) g p - k * wm)
    + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT)

theorem lookup_under_k (c : Ctx) (k : Nat) (s : String) (hs : s ≠ "k") (x : Nat)
    (h : c.lookupVar s = (x : ℂ)) : (c.withVar "k" ((k : ℕ) : ℂ)).lookupVar s = (x : ℂ) := by
  rw [lookupVar_withVar_ne' _ "k" s _ (fun e ↦ hs e.symm)]; exact h

theorem maSum_value (F : Nat) (c : Ctx) (ps : String) (hps : ps ≠ "k")
    (we wm Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p)
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (Wv : ℂ)) (hbv : c.lookupVar "bits" = (b : ℂ))
    (hgv : c.lookupVar "gSep" = (g : ℂ)) (hpv : c.lookupVar "pieceLen" = (p : ℂ))
    (hmv : c.lookupVar "m" = (mv : ℂ)) (hpass : c.lookupVar ps = (passv : ℂ))
    (hnwm : c.lookupVar "numWinMul" = (nwm : ℂ)) (hts : c.lookupVar "tSize" = (tsz : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 6) c (.sum "k" (.var "numWinMul") (maCellE ps)) =
      ((maCliffN we wm Wv b g p mv passv nwm tsz tT : ℕ) : ℂ) := by
  rw [valN_sum ResourceProof.geDefs (F + 6) c "k" (.var "numWinMul") (maCellE ps) nwm
    (fun k ↦ 2 * we + 2 * min wm (vwWidthN ((b + g - 1) / g) g p - k * wm)
      + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT)
    (valN_var _ _ _ _ _ hnwm) ?_, foldl_range_add_eq_sum]
  · rfl
  intro k hk
  set ck := c.withVar "k" ((k : ℕ) : ℂ)
  have u := fun (s : String) (hs : s ≠ "k") (x : Nat) (h : c.lookupVar s = (x : ℂ)) ↦
    lookup_under_k c k s hs x h
  have lk : ck.lookupVar "k" = (k : ℂ) := by simp [ck, Ctx.withVar, Ctx.lookupVar]
  have xs := fun (s : String) (x : Nat) (h : ck.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f ck s x h
  have xg := fun (s : String) (x : Nat) (h : ck.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f ck s x h
  have hk' : k * wm ≤ vwWidthN ((b + g - 1) / g) g p :=
    le_trans (Nat.mul_le_mul_right wm (by omega)) hnw
  have hvw := vwWidth_value (F + 2) ck _ _ _ b g p hb hg (xs _ _ (u _ (by decide) _ hbv) _)
    (xs _ _ (u _ (by decide) _ hgv) _) (xs _ _ (u _ (by decide) _ hpv) _)
  have hmin := FormalRV.Audit.Gidney2025.ResourceProof.evalF_min_nat _ _ _ _ _ _ _ (xs _ _ (u _ (by decide) _ hwm) _)
    (valN_sub _ _ _ _ _ _ _ hvw (evalF_mul_nat _ _ _ _ _ _ _ (xs _ _ lk _)
      (xs _ _ (u _ (by decide) _ hwm) _)) hk')
  have hcl : SExpr.evalF ResourceProof.geDefs (F + 6) ck (.app "cliffLookupAdd" [.add (.var "wExp")
      (.var "wMul"),
      .var "W", .var "bits", .var "gSep", .var "pieceLen", .mul (.add (.mul (.add (.mul (.lit 2)
        (.var "m")) (.var ps)) (.var "numWinMul")) (.var "k")) (.var "tSize")]) =
      ((cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT : ℕ) :
        ℂ) := by
    exact ResourceProof.cliffLookupAdd_value F ck _ _ _ _ _ _ (we + wm) Wv b g p _ tT
      (by omega) (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (xg _ _ (u _ (by decide) _ hwe) f)
        (xg _ _ (u _ (by decide) _ hwm) f))
      (xg _ _ (u _ (by decide) _ hW)) (xg _ _ (u _ (by decide) _ hbv))
      (xg _ _ (u _ (by decide) _ hgv)) (xg _ _ (u _ (by decide) _ hpv))
      (fun f ↦ evalF_mul_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
          (xg _ _ (u _ (by decide) _ hmv) f)) (xg _ _ (u _ hps _ hpass) f))
        (xg _ _ (u _ (by decide) _ hnwm) f)) (xg _ _ lk f)) (xg _ _ (u _ (by decide) _ hts) f))
      harrT
  exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (xs _ _ (u _ (by decide) _ hwe) _))
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hmin)) hcl

def tfpBody : SExpr :=
  .mul (.mul (.lit 2) (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1)))
    (.app "toffRelocAdder" [.add (.sub (.var "pieceLen") (.var "gSep")) (.lit 1)])

def cfpBody : SExpr :=
  .mul (.sub (.app "pieceCount" [.var "bits", .var "gSep"]) (.lit 1))
    (.add (.mul (.lit 14) (.sub (.var "pieceLen") (.var "gSep"))) (.lit 22))

theorem res_toffFoldPair_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "toffFoldPair") =
    some ("toffFoldPair", { params := ["bits", "gSep", "pieceLen"], body := tfpBody }) := rfl

theorem res_cliffFoldPair_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "cliffFoldPair") =
    some ("cliffFoldPair", { params := ["bits", "gSep", "pieceLen"], body := cfpBody }) := rfl

theorem foldPair_values (F : Nat) (c : Ctx) (b g p : Nat) (hb : 0 < b) (hg : 0 < g)
    (hgp : g ≤ p) (hbv : c.lookupVar "bits" = (b : ℂ)) (hgv : c.lookupVar "gSep" = (g : ℂ))
    (hpv : c.lookupVar "pieceLen" = (p : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 4) c (.app "toffFoldPair" [.var "bits", .var "gSep", .var
        "pieceLen"]) =
        ((2 * ((b + g - 1) / g - 1) * (2 * (p - g + 1)) : ℕ) : ℂ) ∧
      SExpr.evalF ResourceProof.geDefs (F + 4) c
        (.app "cliffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"]) =
        ((((b + g - 1) / g - 1) * (14 * (p - g) + 22) : ℕ) : ℂ) := by
  have hP1 : 1 ≤ (b + g - 1) / g := Nat.div_pos (by omega) hg
  constructor
  · rw [evalF_app_any ResourceProof.geDefs (F + 3) c _ _ _ _ res_toffFoldPair_lookup]
    simp only [List.map_cons, List.map_nil, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hgv,
      valN_var _ _ _ _ _ hpv, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
      List.nil_append]
    set c1 : Ctx := { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) ::
      ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars }
    have lb : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    have lg : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    have lp : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) :=
        fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    unfold tfpBody
    exact evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (valN_sub _ _ _ _ _ _ _ (res_pc_value (F + 1) c1 b g hg lb lg) (evalF_lit_any _ _ _ _) hP1))
      (app_lin_value "toffRelocAdder" 2 FormalRV.Audit.GidneyEkera2021.ResourceProof.toffRelocAdder_lookup (F + 2) c1 _ _
        (evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (lp _) (lg _) hgp) (evalF_lit_any _ _ _ _)))
  · rw [evalF_app_any ResourceProof.geDefs (F + 3) c _ _ _ _ res_cliffFoldPair_lookup]
    simp only [List.map_cons, List.map_nil, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hgv,
      valN_var _ _ _ _ _ hpv, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
      List.nil_append]
    set c1 : Ctx := { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) ::
      ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars }
    have lb : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    have lg : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    have lp : ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) :=
        fun f ↦ by
      rw [evalF_var_any]; simp [c1, Ctx.lookupVar]
    unfold cfpBody
    exact evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (res_pc_value (F + 1) c1 b g hg lb lg) (evalF_lit_any _ _ _ _) hP1)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 14)
        (valN_sub _ _ _ _ _ _ _ (lp _) (lg _) hgp)) (evalF_lit_any _ _ _ _))

/-! ### The `gMultiplyAddRwLoaded` column -/

noncomputable def rsCtxMA (dim we wm Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf rsMA dim [("wExp", we), ("wMul", wm), ("W", Wv), ("bits", b), ("gSep", g),
                    ("pieceLen", p), ("m", mv), ("pass", passv), ("numWinMul", nwm),
                    ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem rsMA_resource_is_the_parse :
    rsMA.resource =
      [ (ResKey.toffoli, .add (.mul (.var "numWinMul") (.app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
          (.app "toffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.t, .mul (.lit 7) (.add (.mul (.var "numWinMul") (.app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
          (.app "toffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"])))
      , (ResKey.clifford, .add (.app "cliffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"])
          (.sum "k" (.var "numWinMul") (maCellE "pass")))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .mul (.var "numWinMul")
          (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])) ] := rfl

/-- the pass's cost fields, in the source's shape -/
theorem maRwCost_fields (we wm Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    let P := (b + g - 1) / g
    let c := maRwCost we wm Wv b g p mv passv nwm tsz tT
    c.toff = nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1)) ∧
      c.t = 7 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.cliff = (P - 1) * (14 * (p - g) + 22) + maCliffN we wm Wv b g p mv passv nwm tsz tT ∧
      c.rot = 0 ∧ c.meas = nwm * measLookupAddN (we + wm) Wv := by
  intro P c
  simp only [c, maRwCost, laSumCost, foldAllCost, unfoldAllCost, laRwCost, cost_add_eq,
    Finset.sum_const, Finset.card_range, smul_eq_mul, maCliffN, Finset.sum_const_zero]
  refine ⟨by ring, by ring, ?_, by ring, by ring⟩
  have hs : ∑ k ∈ Finset.range nwm, (2 * we + 2 * cfTrips P g p wm k
      + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT) =
      ∑ k ∈ Finset.range nwm, (2 * we + 2 * min wm (vwWidthN P g p - k * wm)
        + cliffLookupAddN (we + wm) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT) :=
    Finset.sum_congr rfl (fun k hk ↦ by
      rw [cfTrips_eq (le_trans (Nat.mul_le_mul_right wm (by
        have := Finset.mem_range.mp hk; omega)) hnw)])
  rw [hs]; ring

theorem gMultiplyAddRwLoaded_rw_R_count_parsed (dim we wm Wv b g p mv passv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    specCostOK rsMA ResourceProof.geDefs 64 (rsCtxMA dim we wm Wv b g p mv passv nwm tsz tT tB)
      (maRwCost we wm Wv b g p mv passv nwm tsz tT) := by
  set c := rsCtxMA dim we wm Wv b g p mv passv nwm tsz tT tB with hc
  have look : ∀ (s : String) (x : Nat), (s, x) ∈ [("wExp", we), ("wMul", wm), ("W", Wv),
      ("bits", b), ("gSep", g), ("pieceLen", p), ("m", mv), ("pass", passv), ("numWinMul", nwm),
      ("tSize", tsz)] → c.lookupVar s = (x : ℂ) := by
    intro s x hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
      simp [hc, rsCtxMA, Ctx.lookupVar, ctxOf, natEnv]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxMA, Ctx.lookupArr]
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxMA, Ctx.lookupArr]
  have xs := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f c s x h
  have xg := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f c s x h
  have lws : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.add (.var "wExp") (.var "wMul")) =
      ((we + wm : ℕ) : ℂ) := fun f ↦
    evalF_add_nat _ _ _ _ _ _ _ (xg _ _ (look "wExp" we (by simp)) f) (xg _ _ (look "wMul" wm (by simp))
        f)
  have ht : SExpr.evalF ResourceProof.geDefs 64 c (.app "toffLookupAdd"
      [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]) =
      ((toffLookupAddN (we + wm) b g p : ℕ) : ℂ) := by
    exact ResourceProof.toffLookupAdd_value 60 c _ _ _ _ (we + wm) b g p (by omega) lws
      (xg _ _ (look "bits" b (by simp))) (xg _ _ (look "gSep" g (by simp)))
      (xg _ _ (look "pieceLen" p (by simp)))
  have hme : SExpr.evalF ResourceProof.geDefs 64 c (.app "measLookupAdd"
      [.add (.var "wExp") (.var "wMul"), .var "W"]) = ((measLookupAddN (we + wm) Wv : ℕ) : ℂ) := by
    exact ResourceProof.measLookupAdd_value 60 c _ _ (we + wm) Wv lws (xg _ _ (look "W" Wv (by
        simp)))
  obtain ⟨htf, hcf⟩ := foldPair_values 60 c b g p hb hg hgp (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp))
  have hsum := maSum_value 58 c "pass" (by decide) we wm Wv b g p mv passv nwm tsz tT tB hb hg hnw
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) harrT harrB
  have hnv := xs _ _ (look "numWinMul" nwm (by simp)) 64
  obtain ⟨f1, f2, f3, f4, f5⟩ := maRwCost_fields we wm Wv b g p mv passv nwm tsz tT tB hnw
  intro key val hmem
  rw [rsMA_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · show ((maRwCost we wm Wv b g p mv passv nwm tsz tT).toff : ℤ) = _
    rw [f1]
    exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hnv ht) htf)
  · show ((maRwCost we wm Wv b g p mv passv nwm tsz tT).t : ℤ) = _
    rw [f2]
    exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hnv ht) htf))
  · show ((maRwCost we wm Wv b g p mv passv nwm tsz tT).cliff : ℤ) = _
    rw [f3]
    exact toI_of_natCast_eq (evalF_add_nat _ _ _ _ _ _ _ hcf hsum)
  · show ((maRwCost we wm Wv b g p mv passv nwm tsz tT).rot : ℤ) = _
    rw [f4]
    exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · show ((maRwCost we wm Wv b g p mv passv nwm tsz tT).meas : ℤ) = _
    rw [f5]
    exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ _ _ hnv hme)

/-- the `gMultiplyAddRwLoaded` column -/
theorem gMultiplyAddRwLoaded_rw_R_count_parsed_holds (dim we wm Wv b g p mv passv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) (hw2 : 2 ≤ we + wm) (env : VarEnv)
    (off : Nat) (weE wmE WE bE gE pE pbE wbE obE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = we)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wm)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hbE : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hgE : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hpE : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hmE : mE.eval env [("T", tT), ("Tbar", tB)] = mv)
    (hpass : passE.eval env [("T", tT), ("Tbar", tB)] = passv)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (hts : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt ResourceProof.geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (we + wm) + 28) env
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
            cbE] m))
      rsMA ResourceProof.geDefs 64 (rsCtxMA dim we wm Wv b g p mv passv nwm tsz tT tB) := by
  have h := gMultiplyAddRwLoaded_rw_elab_cost env env off weE wmE WE bE gE pE pbE wbE obE azE ebE
    ewE mE passE nwE nwmE tszE ctE cbE m hm tT rfl (by rw [hwe, hwm]; exact hw2)
  rw [hwe, hwm, hW, hbE, hgE, hpE, hmE, hpass, hnwm, hts] at h
  exact Meaning.SpecCost.intro h
    (gMultiplyAddRwLoaded_rw_R_count_parsed dim we wm Wv b g p mv passv nwm tsz tT tB hb hg hgp hnw)

end GERunway

#verify_clean GERunway.gMultiplyAddRwLoaded_rw_R_count_parsed_holds
