import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplicationColumn

/-!
# Runway resource column: the modular exponentiation

This module proves the runway resource column of `gModExpIdealLoaded`
(`gModExpIdealLoaded_rw_R_count_parsed_holds`), which repeats the two-pass multiplication over the
multiplications (`modExpRwCost`). Its `resource` line is `toffLaChain`, `cliffLaChain` and `measLaChain`,
the first two carrying the fold pairs; `toffLaChain_rw_value` and `cliffLaChain_rw_value` evaluate them.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: the runway modular exponentiation

`gModExpIdealLoaded` repeats the two-pass multiplication over the multiplications. Its `resource`
line is `toffLaChain`, `cliffLaChain` and `measLaChain`; the first two now carry the fold pairs. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN
  measLaChainN maStride meBody)
open GEWordContract

theorem gModExpIdealLoaded_rw_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "gModExpIdealLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "outBase", "addrZone", "expWire", "numMults", "numWin", "numWinMul",
                    "tSize", "ctrl", "cb", "nA"]
      ∧ d.body = meBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
          (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "outBase") (.var "addrZone")
          (.var "expWire") (.var "numMults") (.var "numWin") (.var "numWinMul") (.var "tSize")
          (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- the multiplications, one after another -/
def modExpRwCost (we wm Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  { t := ∑ m ∈ Finset.range nm, (mulRwCost we wm Wv b g p m nwm tsz tT).t,
    toff := ∑ m ∈ Finset.range nm, (mulRwCost we wm Wv b g p m nwm tsz tT).toff,
    cliff := ∑ m ∈ Finset.range nm, (mulRwCost we wm Wv b g p m nwm tsz tT).cliff,
    rot := ∑ m ∈ Finset.range nm, (mulRwCost we wm Wv b g p m nwm tsz tT).rot,
    meas := ∑ m ∈ Finset.range nm, (mulRwCost we wm Wv b g p m nwm tsz tT).meas }

set_option maxHeartbeats 2000000 in
theorem gModExpIdealLoaded_rw_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE obE azE xwE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (tT : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ weE.eval eenv aenv + wmE.eval eenv aenv) :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 32)
        eenv
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, xwE, nmE, nwE, nwmE, tszE, ctE, cbE, naE]
          m)).costN? 0 lenv aenv
      = some (modExpRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
          (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) (nmE.eval eenv aenv)
          (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gModExpIdealLoaded_rw_defines
  set we := weE.eval eenv aenv
  set wm := wmE.eval eenv aenv
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, xwE, nmE, nwE, nwmE, tszE, ctE, cbE, naE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = meBody (.lit we) (.lit wm) (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
          (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (wbE.eval eenv aenv)) (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (xwE.eval eenv aenv))
          (.lit (nmE.eval eenv aenv)) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
          (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (we + wm) with hW6
  show (elabAt ResourceProof.geGadgets aenv (f + W6 + 30 + 2) eenv
    (Circ.call "gModExpIdealLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, xwE, nmE, nwE, nwmE, tszE, ctE, cbE, naE]
      m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := ResourceProof.geGadgets) (aenv := aenv) eenv lenv (f + W6 + 30) hfind
    [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, xwE, nmE, nwE, nwmE, tszE, ctE, cbE, naE] hm
    rfl hsub
    (fun k ↦ mulRwCost we wm (WE.eval eenv aenv) (bE.eval eenv aenv) (gE.eval eenv aenv)
      (pE.eval eenv aenv) k (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT)
    (fun k ↦ by
      have h := gMultiplicationRwLoaded_rw_elab_cost (aenv := aenv)
        (("m", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f (.lit we) (.lit wm)
        (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
        (.lit (pE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv))
        (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv)) (.lit (xwE.eval eenv aenv))
        (.var "m") (.var "m")
        (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv))
        (.lit (ctE.eval eenv aenv))
        (.add (.lit (cbE.eval eenv aenv)) (.mul (.var "m") (.mul (.mul (.lit 2)
          (.lit (nwmE.eval eenv aenv))) (maStride (.lit we) (.lit wm) (.lit (WE.eval eenv aenv))))))
        (MapExpr.gen (.var "#i")) rfl tT hTT (by simpa [nexpr_eval] using hw2)
      simpa [nexpr_eval, hW6] using h)) ?_
  simp only [nexpr_eval, Nat.sub_zero, modExpRwCost]

/-! ### The `laChain` defines, evaluated -/

def tlcBody : SExpr :=
  .mul (.mul (.lit 2) (.var "numMults")) (.add (.mul (.var "numWinMul") (.app "toffLookupAdd"
    [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
    (.app "toffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"]))

def clcBody : SExpr := .sum "m" (.var "numMults") pairE

def tlcParams : List String :=
  ["wExp", "wMul", "bits", "gSep", "pieceLen", "numMults", "numWinMul"]

def clcParams : List String :=
  ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "numMults", "numWinMul", "tSize"]

theorem res_toffLaChain_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "toffLaChain") =
    some ("toffLaChain", { params := tlcParams, body := tlcBody }) := rfl

theorem res_cliffLaChain_lookup : ResourceProof.geDefs.find? (fun p => p.1 == "cliffLaChain") =
    some ("cliffLaChain", { params := clcParams, body := clcBody }) := rfl

theorem toffLaChain_rw_value (c : Ctx) (we wm b g p nm nwm : Nat) (hb : 0 < b) (hg : 0 < g)
    (hgp : g ≤ p) (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hbv : c.lookupVar "bits" = (b : ℂ)) (hgv : c.lookupVar "gSep" = (g : ℂ))
    (hpv : c.lookupVar "pieceLen" = (p : ℂ)) (hnm : c.lookupVar "numMults" = (nm : ℂ))
    (hnw : c.lookupVar "numWinMul" = (nwm : ℂ)) :
    SExpr.evalF ResourceProof.geDefs 64 c (.app "toffLaChain" [.var "wExp", .var "wMul", .var
        "bits",
      .var "gSep", .var "pieceLen", .var "numMults", .var "numWinMul"]) =
      ((2 * nm * (nwm * toffLookupAddN (we + wm) b g p +
        2 * ((b + g - 1) / g - 1) * (2 * (p - g + 1))) : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
      res_toffLaChain_lookup]
  simp only [tlcParams, List.map_cons, List.map_nil, valN_var _ _ _ _ _ hwe,
    valN_var _ _ _ _ _ hwm, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hgv,
    valN_var _ _ _ _ _ hpv, valN_var _ _ _ _ _ hnm, valN_var _ _ _ _ _ hnw,
    List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append]
  set c1 : Ctx := { c with vars := ("wExp", ((we : ℕ) : ℂ)) :: ("wMul", ((wm : ℕ) : ℂ)) ::
    ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: ("pieceLen", ((p : ℕ) : ℂ)) ::
    ("numMults", ((nm : ℕ) : ℂ)) :: ("numWinMul", ((nwm : ℕ) : ℂ)) :: c.vars } with hc1
  have lk : ∀ (s : String) (x : Nat), c1.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have xg : ∀ (s : String) (x : Nat), c1.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c1 (.var s) = ((x : ℕ) : ℂ) :=
    fun s x h f ↦ valN_var _ _ _ _ _ h
  have e1 : c1.lookupVar "wExp" = (we : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e2 : c1.lookupVar "wMul" = (wm : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e3 : c1.lookupVar "bits" = (b : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e4 : c1.lookupVar "gSep" = (g : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e5 : c1.lookupVar "pieceLen" = (p : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e6 : c1.lookupVar "numMults" = (nm : ℂ) := by simp [hc1, Ctx.lookupVar]
  have e7 : c1.lookupVar "numWinMul" = (nwm : ℂ) := by simp [hc1, Ctx.lookupVar]
  have ht : SExpr.evalF ResourceProof.geDefs 63 c1 (.app "toffLookupAdd"
      [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]) =
      ((toffLookupAddN (we + wm) b g p : ℕ) : ℂ) := by
    exact ResourceProof.toffLookupAdd_value 59 c1 _ _ _ _ (we + wm) b g p (by omega)
      (fun f ↦ evalF_add_nat _ _ _ _ _ _ _ (xg _ _ e1 f) (xg _ _ e2 f)) (xg _ _ e3) (xg _ _ e4)
      (xg _ _ e5)
  unfold tlcBody
  exact evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (lk _ _ e6 _))
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lk _ _ e7 _) ht)
      (foldPair_values 59 c1 b g p hb hg hgp e3 e4 e5).1)

theorem cliffLaChain_rw_value (c : Ctx) (we wm Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat)
    (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw' : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p)
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (Wv : ℂ)) (hbv : c.lookupVar "bits" = (b : ℂ))
    (hgv : c.lookupVar "gSep" = (g : ℂ)) (hpv : c.lookupVar "pieceLen" = (p : ℂ))
    (hnm : c.lookupVar "numMults" = (nm : ℂ)) (hnw : c.lookupVar "numWinMul" = (nwm : ℂ))
    (hts : c.lookupVar "tSize" = (tsz : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs 64 c (.app "cliffLaChain" [.var "wExp", .var "wMul", .var "W",
        .var "bits",
      .var "gSep", .var "pieceLen", .var "numMults", .var "numWinMul", .var "tSize"]) =
      ((∑ mv ∈ Finset.range nm, pairCliffN we wm Wv b g p mv nwm tsz tT : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl, evalF_app_any ResourceProof.geDefs 63 c _ _ _ _
      res_cliffLaChain_lookup]
  simp only [clcParams, List.map_cons, List.map_nil, valN_var _ _ _ _ _ hwe,
    valN_var _ _ _ _ _ hwm, valN_var _ _ _ _ _ hW, valN_var _ _ _ _ _ hbv, valN_var _ _ _ _ _ hgv,
    valN_var _ _ _ _ _ hpv, valN_var _ _ _ _ _ hnm, valN_var _ _ _ _ _ hnw,
    valN_var _ _ _ _ _ hts, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
    List.nil_append]
  set c2 : Ctx := { c with vars := ("wExp", ((we : ℕ) : ℂ)) :: ("wMul", ((wm : ℕ) : ℂ)) ::
    ("W", ((Wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) ::
    ("pieceLen", ((p : ℕ) : ℂ)) :: ("numMults", ((nm : ℕ) : ℂ)) ::
    ("numWinMul", ((nwm : ℕ) : ℂ)) :: ("tSize", ((tsz : ℕ) : ℂ)) :: c.vars } with hc2
  have e : ∀ (s : String) (x : Nat), (s, x) ∈ [("wExp", we), ("wMul", wm), ("W", Wv),
      ("bits", b), ("gSep", g), ("pieceLen", p), ("numMults", nm), ("numWinMul", nwm),
      ("tSize", tsz)] → c2.lookupVar s = (x : ℂ) := by
    intro s x hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [hc2, Ctx.lookupVar]
  unfold clcBody
  rw [valN_sum ResourceProof.geDefs 63 c2 "m" (.var "numMults") pairE nm
    (fun mv ↦ pairCliffN we wm Wv b g p mv nwm tsz tT)
    (valN_var _ _ _ _ _ (e _ _ (by simp))) ?_, foldl_range_add_eq_sum]
  intro mv _
  have u := fun (s : String) (hs : s ≠ "m") (x : Nat) (h : c2.lookupVar s = (x : ℂ)) ↦
    lookup_under c2 "m" mv s hs x h
  exact pair_value 57 _ we wm Wv b g p mv nwm tsz tT tB hb hg hgp hnw'
    (u _ (by decide) _ (e _ _ (by simp))) (u _ (by decide) _ (e _ _ (by simp)))
    (u _ (by decide) _ (e _ _ (by simp))) (u _ (by decide) _ (e _ _ (by simp)))
    (u _ (by decide) _ (e _ _ (by simp))) (u _ (by decide) _ (e _ _ (by simp)))
    (lookup_self c2 "m" mv) (u _ (by decide) _ (e _ _ (by simp)))
    (u _ (by decide) _ (e _ _ (by simp))) harrT harrB

/-! ### The `gModExpIdealLoaded` column -/

noncomputable def rsCtxME (dim we wm Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf rsME dim [("wExp", we), ("wMul", wm), ("W", Wv), ("bits", b), ("gSep", g),
                    ("pieceLen", p), ("numMults", nm), ("numWinMul", nwm), ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem rsME_resource_is_the_parse :
    rsME.resource =
      [ (ResKey.toffoli, .app "toffLaChain" [.var "wExp", .var "wMul", .var "bits", .var "gSep",
          .var "pieceLen", .var "numMults", .var "numWinMul"])
      , (ResKey.t, .mul (.lit 7) (.app "toffLaChain" [.var "wExp", .var "wMul", .var "bits",
          .var "gSep", .var "pieceLen", .var "numMults", .var "numWinMul"]))
      , (ResKey.clifford, .app "cliffLaChain" [.var "wExp", .var "wMul", .var "W", .var "bits",
          .var "gSep", .var "pieceLen", .var "numMults", .var "numWinMul", .var "tSize"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measLaChain" [.var "wExp", .var "wMul", .var "W", .var "numMults",
          .var "numWinMul"]) ] := rfl

theorem modExpRwCost_fields (we wm Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    let c := modExpRwCost we wm Wv b g p nm nwm tsz tT
    c.toff = 2 * nm * (nwm * toffLookupAddN (we + wm) b g p +
        2 * ((b + g - 1) / g - 1) * (2 * (p - g + 1))) ∧
      c.t = 7 * (2 * nm * (nwm * toffLookupAddN (we + wm) b g p +
        2 * ((b + g - 1) / g - 1) * (2 * (p - g + 1)))) ∧
      c.cliff = ∑ mv ∈ Finset.range nm, pairCliffN we wm Wv b g p mv nwm tsz tT ∧
      c.rot = 0 ∧ c.meas = measLaChainN we wm Wv nm nwm := by
  intro c
  have F := fun mv ↦ mulRwCost_fields we wm Wv b g p mv nwm tsz tT tB hnw
  simp only [c, modExpRwCost]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun mv _ ↦ (F mv).1), Finset.sum_const, Finset.card_range,
      smul_eq_mul]; ring
  · rw [Finset.sum_congr rfl (fun mv _ ↦ (F mv).2.1), Finset.sum_const, Finset.card_range,
      smul_eq_mul]; ring
  · exact Finset.sum_congr rfl (fun mv _ ↦ (F mv).2.2.1)
  · rw [Finset.sum_congr rfl (fun mv _ ↦ (F mv).2.2.2.1)]; simp
  · rw [Finset.sum_congr rfl (fun mv _ ↦ (F mv).2.2.2.2), Finset.sum_const, Finset.card_range,
      smul_eq_mul, measLaChainN]; ring

theorem gModExpIdealLoaded_rw_R_count_parsed (dim we wm Wv b g p nm nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    specCostOK rsME ResourceProof.geDefs 64 (rsCtxME dim we wm Wv b g p nm nwm tsz tT tB)
      (modExpRwCost we wm Wv b g p nm nwm tsz tT) := by
  set c := rsCtxME dim we wm Wv b g p nm nwm tsz tT tB with hc
  have look : ∀ (s : String) (x : Nat), (s, x) ∈ [("wExp", we), ("wMul", wm), ("W", Wv),
      ("bits", b), ("gSep", g), ("pieceLen", p), ("numMults", nm), ("numWinMul", nwm),
      ("tSize", tsz)] → c.lookupVar s = (x : ℂ) := by
    intro s x hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
      simp [hc, rsCtxME, Ctx.lookupVar, ctxOf, natEnv]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxME, Ctx.lookupArr]
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxME, Ctx.lookupArr]
  have xg := fun (s : String) (x : Nat) (h : c.lookupVar s = (x : ℂ)) (f : Nat) ↦
    valN_var ResourceProof.geDefs f c s x h
  have htl := toffLaChain_rw_value c we wm b g p nm nwm hb hg hgp (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp))
  have hcl := cliffLaChain_rw_value c we wm Wv b g p nm nwm tsz tT tB hb hg hgp hnw
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) harrT harrB
  have hml : SExpr.evalF ResourceProof.geDefs 64 c (.app "measLaChain" [.var "wExp", .var "wMul",
      .var "W",
      .var "numMults", .var "numWinMul"]) = ((measLaChainN we wm Wv nm nwm : ℕ) : ℂ) := by
    exact ResourceProof.measLaChain_value 59 c _ _ _ _ _ we wm Wv nm nwm
      (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp)))
      (xg _ _ (look _ _ (by simp))) (xg _ _ (look _ _ (by simp)))
  obtain ⟨f1, f2, f3, f4, f5⟩ := modExpRwCost_fields we wm Wv b g p nm nwm tsz tT tB hnw
  intro key val hmem
  rw [rsME_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · show ((modExpRwCost we wm Wv b g p nm nwm tsz tT).toff : ℤ) = _
    rw [f1]; exact toI_of_natCast_eq htl
  · show ((modExpRwCost we wm Wv b g p nm nwm tsz tT).t : ℤ) = _
    rw [f2]; exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) htl)
  · show ((modExpRwCost we wm Wv b g p nm nwm tsz tT).cliff : ℤ) = _
    rw [f3]; exact toI_of_natCast_eq hcl
  · show ((modExpRwCost we wm Wv b g p nm nwm tsz tT).rot : ℤ) = _
    rw [f4]; exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · show ((modExpRwCost we wm Wv b g p nm nwm tsz tT).meas : ℤ) = _
    rw [f5]; exact toI_of_natCast_eq hml

/-- the `gModExpIdealLoaded` column -/
theorem gModExpIdealLoaded_rw_R_count_parsed_holds (dim we wm Wv b g p nm nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) (hw2 : 2 ≤ we + wm) (env : VarEnv)
    (off : Nat) (weE wmE WE bE gE pE pbE wbE obE azE xwE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = we)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wm)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hbE : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hgE : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hpE : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hnmE : nmE.eval env [("T", tT), ("Tbar", tB)] = nm)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (hts : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt ResourceProof.geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (we + wm) + 32) env
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, xwE, nmE, nwE, nwmE, tszE, ctE, cbE, naE]
          m))
      rsME ResourceProof.geDefs 64 (rsCtxME dim we wm Wv b g p nm nwm tsz tT tB) := by
  have h := gModExpIdealLoaded_rw_elab_cost env env off weE wmE WE bE gE pE pbE wbE obE azE xwE
    nmE nwE nwmE tszE ctE cbE naE m hm tT rfl (by rw [hwe, hwm]; exact hw2)
  rw [hwe, hwm, hW, hbE, hgE, hpE, hnmE, hnwm, hts] at h
  exact Meaning.SpecCost.intro h
    (gModExpIdealLoaded_rw_R_count_parsed dim we wm Wv b g p nm nwm tsz tT tB hb hg hgp hnw)

end GERunway

#verify_clean GERunway.gModExpIdealLoaded_rw_R_count_parsed_holds
