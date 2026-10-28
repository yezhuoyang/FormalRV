import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.MultiplyAddColumn

/-!
# Runway resource column: a two-pass multiplication

This module proves the runway resource column of `gMultiplicationRwLoaded`
(`gMultiplicationRwLoaded_rw_R_count_parsed_holds`), a multiplication made of two runway passes
(`mulRwCost`). Its `resource` line is the passes' line doubled; `pair_value` evaluates the two passes'
`clifford` sum as the source writes it. The modular exponentiation that repeats it is in `ModExpColumn`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource columns: a multiplication (two passes) and the modular exponentiation

`gMultiplicationRwLoaded` is two runway passes; `gModExpIdealLoaded` repeats it over the
multiplications. Their `resource` lines are the passes' lines doubled and the `laChain` defines,
which now carry the fold pairs. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (toffLookupAddN cliffLookupAddN measLookupAddN
  measLaChainN maStride mrwBody meBody)
open GEWordContract

qparmspec_def rsMul from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gMultiplicationRwLoaded"
qparmspec_def rsME from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gModExpIdealLoaded"

theorem lookup_under (c : Ctx) (v : String) (x : Nat) (s : String) (hs : s ≠ v) (y : Nat)
    (h : c.lookupVar s = (y : ℂ)) : (c.withVar v ((x : ℕ) : ℂ)).lookupVar s = (y : ℂ) := by
  rw [lookupVar_withVar_ne' _ v s _ (fun e ↦ hs e.symm)]; exact h

theorem lookup_self (c : Ctx) (v : String) (x : Nat) :
    (c.withVar v ((x : ℕ) : ℂ)).lookupVar v = (x : ℂ) := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-! ### `gMultiplicationRwLoaded` -/

theorem gMultiplicationRwLoaded_rw_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "gMultiplicationRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "outBase", "addrZone", "eBase", "eWin", "m", "numWin", "numWinMul", "tSize",
                    "ctrl", "cb"]
      ∧ d.body = mrwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
          (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "outBase") (.var "addrZone")
          (.var "eBase")
          (.var "eWin") (.var "m") (.var "numWin") (.var "numWinMul") (.var "tSize")
          (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- the two passes of a multiplication -/
def mulRwCost (we wm Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  maRwCost we wm Wv b g p mv 0 nwm tsz tT + maRwCost we wm Wv b g p mv 1 nwm tsz tT

set_option maxHeartbeats 2000000 in
theorem gMultiplicationRwLoaded_rw_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE obE azE ebE ewE mE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (tT : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ weE.eval eenv aenv + wmE.eval eenv aenv) :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 30)
        eenv
        (Circ.call "gMultiplicationRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE]
          m)).costN? 0 lenv aenv
      = some (mulRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
          (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv)
          (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplicationRwLoaded_rw_defines
  set we := weE.eval eenv aenv
  set wm := wmE.eval eenv aenv
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = mrwBody (.lit we) (.lit wm) (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
          (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (wbE.eval eenv aenv)) (.lit (obE.eval eenv aenv))
          (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv))
          (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv)) (.lit (nwE.eval eenv aenv))
          (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (we + wm) with hW6
  show (elabAt ResourceProof.geGadgets aenv (f + W6 + 29 + 1) eenv
    (Circ.call "gMultiplicationRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE]
      m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + W6 + 29) eenv hfind
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE] hm,
      hsub,
    show f + W6 + 29 = f + W6 + 28 + 1 from rfl, FormalRV.QParam.elab_seq]
  have h0 := gMultiplyAddRwLoaded_rw_elab_cost (aenv := aenv) eenv lenv f (.lit we) (.lit wm)
    (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
    (.lit (pE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv))
    (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv))
    (.lit (ewE.eval eenv aenv))
    (.lit (mE.eval eenv aenv)) (.lit 0) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv))
    (MapExpr.gen (.var "#i")) rfl tT hTT hw2
  have h1 := gMultiplyAddRwLoaded_rw_elab_cost (aenv := aenv) eenv lenv f (.lit we) (.lit wm)
    (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
    (.lit (pE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv))
    (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv))
    (.lit (ewE.eval eenv aenv))
    (.lit (mE.eval eenv aenv)) (.lit 1) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
    (.add (.lit (cbE.eval eenv aenv)) (.mul (.lit (nwmE.eval eenv aenv))
      (maStride (.lit we) (.lit wm) (.lit (WE.eval eenv aenv)))))
    (MapExpr.gen (.var "#i")) rfl tT hTT hw2
  simp only [nexpr_eval] at h0 h1
  exact cost_seq h0 h1

/-! ### The two-pass `clifford` sum -/

/-- the two passes' `clifford` sum, as the source writes it -/
def pairE : SExpr :=
  .sum "p" (.lit 2) (.add (.app "cliffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"])
    (.sum "k" (.var "numWinMul") (maCellE "p")))

def pairCliffN (we wm Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ q ∈ Finset.range 2, (((b + g - 1) / g - 1) * (14 * (p - g) + 22) +
    maCliffN we wm Wv b g p mv q nwm tsz tT)

theorem pair_value (F : Nat) (c : Ctx) (we wm Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p) (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p)
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (Wv : ℂ)) (hbv : c.lookupVar "bits" = (b : ℂ))
    (hgv : c.lookupVar "gSep" = (g : ℂ)) (hpv : c.lookupVar "pieceLen" = (p : ℂ))
    (hmv : c.lookupVar "m" = (mv : ℂ)) (hnwm : c.lookupVar "numWinMul" = (nwm : ℂ))
    (hts : c.lookupVar "tSize" = (tsz : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs (F + 6) c pairE = ((pairCliffN we wm Wv b g p mv nwm tsz tT
        : ℕ) : ℂ) := by
  unfold pairE
  rw [valN_sum ResourceProof.geDefs (F + 6) c "p" (.lit 2) _ 2
    (fun q ↦ ((b + g - 1) / g - 1) * (14 * (p - g) + 22) + maCliffN we wm Wv b g p mv q nwm tsz tT)
    (evalF_lit_any _ _ _ _) ?_, foldl_range_add_eq_sum]
  · rfl
  intro q _
  have u := fun (s : String) (hs : s ≠ "p") (x : Nat) (h : c.lookupVar s = (x : ℂ)) ↦
    lookup_under c "p" q s hs x h
  exact evalF_add_nat _ _ _ _ _ _ _
    (foldPair_values (F + 2) _ b g p hb hg hgp (u _ (by decide) _ hbv) (u _ (by decide) _ hgv)
      (u _ (by decide) _ hpv)).2
    (maSum_value F _ "p" (by decide) we wm Wv b g p mv q nwm tsz tT tB hb hg hnw
      (u _ (by decide) _ hwe) (u _ (by decide) _ hwm) (u _ (by decide) _ hW)
      (u _ (by decide) _ hbv) (u _ (by decide) _ hgv) (u _ (by decide) _ hpv)
      (u _ (by decide) _ hmv) (lookup_self c "p" q) (u _ (by decide) _ hnwm)
      (u _ (by decide) _ hts) harrT harrB)

/-! ### The `gMultiplicationRwLoaded` column -/

noncomputable def rsCtxMul (dim we wm Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf rsMul dim [("wExp", we), ("wMul", wm), ("W", Wv), ("bits", b), ("gSep", g),
                     ("pieceLen", p), ("m", mv), ("numWinMul", nwm), ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem rsMul_resource_is_the_parse :
    rsMul.resource =
      [ (ResKey.toffoli, .mul (.lit 2) (.add (.mul (.var "numWinMul") (.app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
          (.app "toffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"])))
      , (ResKey.t, .mul (.lit 14) (.add (.mul (.var "numWinMul") (.app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
          (.app "toffFoldPair" [.var "bits", .var "gSep", .var "pieceLen"])))
      , (ResKey.clifford, pairE)
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .mul (.mul (.lit 2) (.var "numWinMul"))
          (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])) ] := rfl

theorem mulRwCost_fields (we wm Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    let P := (b + g - 1) / g
    let c := mulRwCost we wm Wv b g p mv nwm tsz tT
    c.toff = 2 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.t = 14 * (nwm * toffLookupAddN (we + wm) b g p + 2 * (P - 1) * (2 * (p - g + 1))) ∧
      c.cliff = pairCliffN we wm Wv b g p mv nwm tsz tT ∧
      c.rot = 0 ∧ c.meas = 2 * nwm * measLookupAddN (we + wm) Wv := by
  intro P c
  obtain ⟨a1, a2, a3, a4, a5⟩ := maRwCost_fields we wm Wv b g p mv 0 nwm tsz tT tB hnw
  obtain ⟨b1, b2, b3, b4, b5⟩ := maRwCost_fields we wm Wv b g p mv 1 nwm tsz tT tB hnw
  simp only [c, mulRwCost, cost_add_eq, pairCliffN, Finset.sum_range_succ, Finset.sum_range_zero]
  rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
  refine ⟨by ring, by ring, by ring, rfl, by ring⟩

theorem gMultiplicationRwLoaded_rw_R_count_parsed (dim we wm Wv b g p mv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    specCostOK rsMul ResourceProof.geDefs 64 (rsCtxMul dim we wm Wv b g p mv nwm tsz tT tB)
      (mulRwCost we wm Wv b g p mv nwm tsz tT) := by
  set c := rsCtxMul dim we wm Wv b g p mv nwm tsz tT tB with hc
  have look : ∀ (s : String) (x : Nat), (s, x) ∈ [("wExp", we), ("wMul", wm), ("W", Wv),
      ("bits", b), ("gSep", g), ("pieceLen", p), ("m", mv), ("numWinMul", nwm),
      ("tSize", tsz)] → c.lookupVar s = (x : ℂ) := by
    intro s x hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|
      ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
      simp [hc, rsCtxMul, Ctx.lookupVar, ctxOf, natEnv]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxMul, Ctx.lookupArr]
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxMul, Ctx.lookupArr]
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
  have htf := (foldPair_values 60 c b g p hb hg hgp (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp))).1
  have hpair := pair_value 58 c we wm Wv b g p mv nwm tsz tT tB hb hg hgp hnw
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp)) (look _ _ (by simp))
    (look _ _ (by simp)) harrT harrB
  have hnv := xs _ _ (look "numWinMul" nwm (by simp)) 64
  obtain ⟨f1, f2, f3, f4, f5⟩ := mulRwCost_fields we wm Wv b g p mv nwm tsz tT tB hnw
  intro key val hmem
  rw [rsMul_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · show ((mulRwCost we wm Wv b g p mv nwm tsz tT).toff : ℤ) = _
    rw [f1]
    exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hnv ht) htf))
  · show ((mulRwCost we wm Wv b g p mv nwm tsz tT).t : ℤ) = _
    rw [f2]
    exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 14 _ (evalF_lit_any _ _ _ _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hnv ht) htf))
  · show ((mulRwCost we wm Wv b g p mv nwm tsz tT).cliff : ℤ) = _
    rw [f3]
    exact toI_of_natCast_eq hpair
  · show ((mulRwCost we wm Wv b g p mv nwm tsz tT).rot : ℤ) = _
    rw [f4]
    exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · show ((mulRwCost we wm Wv b g p mv nwm tsz tT).meas : ℤ) = _
    rw [f5]
    exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hnv) hme)

/-- the `gMultiplicationRwLoaded` column -/
theorem gMultiplicationRwLoaded_rw_R_count_parsed_holds (dim we wm Wv b g p mv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hgp : g ≤ p)
    (hnw : (nwm - 1) * wm ≤ vwWidthN ((b + g - 1) / g) g p) (hw2 : 2 ≤ we + wm) (env : VarEnv)
    (off : Nat) (weE wmE WE bE gE pE pbE wbE obE azE ebE ewE mE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = we)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wm)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hbE : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hgE : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hpE : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hmE : mE.eval env [("T", tT), ("Tbar", tB)] = mv)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (hts : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt ResourceProof.geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (we + wm) + 30) env
        (Circ.call "gMultiplicationRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, obE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE]
          m))
      rsMul ResourceProof.geDefs 64 (rsCtxMul dim we wm Wv b g p mv nwm tsz tT tB) := by
  have h := gMultiplicationRwLoaded_rw_elab_cost env env off weE wmE WE bE gE pE pbE wbE obE azE ebE
    ewE mE nwE nwmE tszE ctE cbE m hm tT rfl (by rw [hwe, hwm]; exact hw2)
  rw [hwe, hwm, hW, hbE, hgE, hpE, hmE, hnwm, hts] at h
  exact Meaning.SpecCost.intro h
    (gMultiplicationRwLoaded_rw_R_count_parsed dim we wm Wv b g p mv nwm tsz tT tB hb hg hgp hnw)

end GERunway

#verify_clean GERunway.gMultiplicationRwLoaded_rw_R_count_parsed_holds
