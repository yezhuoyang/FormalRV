import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Runway.CopyFoldedColumn

/-!
# Runway resource column: the loaded lookup-addition with a folded window

This module proves the runway resource column of `gLaRwAtLoaded` (`gLaRwAtLoaded_rw_R_count_parsed_holds`),
on the windows the multiplication uses: it copies the exponent window (`copyWindowTo`) and the multiplicand
window of the folded register (`geCopyFoldedWindow`), runs the unchanged `gLaRunwayAt`, and uncopies
(`laRwCost`). Its `clifford` line is `2·wExp + 2·min(wMul, vwWidth − k·wMul) + cliffLookupAdd(…)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## Resource column: the loaded lookup-addition with a folded multiplicand window

The `gLaRwAtLoaded` copies the exponent window (`copyWindowTo`) and the multiplicand window
of the folded register (`geCopyFoldedWindow`), runs the unchanged `gLaRunwayAt`, and uncopies.
Its `clifford` line is `2·wExp + 2·min(wMul, vwWidth − k·wMul) + cliffLookupAdd(…)`. -/

namespace GERunway

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisCostAlgebra (cost_seq cost_add_eq)
open FormalRV.Audit.GidneyEkera2021
open FormalRV.Audit.GidneyEkera2021.ResourceProof (copyWindowCost laRunwayCost toffLookupAddN
  cliffLookupAddN measLookupAddN)
open GEWordContract

qparmspec_def rsLA from "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "gLaRwAtLoaded"

abbrev laRwBody (WE WM WW BITS GS PL SB TB OB AZ EB EW K CT TO CB : GExpr) : Circ :=
  Circ.seq (Circ.call "copyWindowTo" [WE, EB, EW, AZ] (MapExpr.gen (.var "#i")))
    (Circ.seq (Circ.call "geCopyFoldedWindow" [BITS, GS, PL, SB, WM, K, .add AZ WE]
        (MapExpr.gen (.var "#i")))
      (Circ.seq (Circ.call "gLaRunwayAt"
          [.add WE WM, WW, BITS, GS, PL, AZ, .add AZ (.add WE WM),
            .add AZ (.mul (.lit 2) (.add WE WM)),
            .add (.add AZ (.mul (.lit 2) (.add WE WM)))
              (.pow (.lit 2) (.div (.add WE WM) (.lit 2))), TB, OB, CT, TO, CB]
          (MapExpr.gen (.var "#i")))
        (Circ.seq (Circ.call "geCopyFoldedWindow"
            [BITS, GS, PL, SB, WM, K, .add AZ WE] (MapExpr.gen (.var "#i")))
          (Circ.call "copyWindowTo" [WE, EB, EW, AZ] (MapExpr.gen (.var "#i"))))))

theorem gLaRwAtLoaded_rw_defines :
    ∃ d : GadgetDef, GadgetEnv.find ResourceProof.geGadgets "gLaRwAtLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "srcBase", "tgtBase",
                    "outBase", "addrZone", "eBase", "eWin", "m", "k", "ctrl", "tOff", "cb"]
      ∧ d.body = laRwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
          (.var "pieceLen") (.var "srcBase") (.var "tgtBase") (.var "outBase") (.var "addrZone")
          (.var "eBase") (.var "eWin") (.var "k") (.var "ctrl") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- one loaded lookup-addition: the lookup-add plus the four copies -/
def laRwCost (weV wmV Wv b g p k tOffv : Nat) (tT : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN (weV + wmV) b g p, toff := toffLookupAddN (weV + wmV) b g p,
    cliff := 2 * weV + 2 * cfTrips ((b + g - 1) / g) g p wmV k
      + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT,
    meas := measLookupAddN (weV + wmV) Wv }

set_option maxHeartbeats 2000000 in
theorem gLaRwAtLoaded_rw_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE sbE tbE obE azE ebE ewE mE kE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (tT : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hw2 : 2 ≤ weE.eval eenv aenv + wmE.eval eenv aenv) :
    (elabAt ResourceProof.geGadgets aenv (f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 24)
        eenv
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, obE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
          0 lenv aenv
      = some (laRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
          (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) (kE.eval eenv aenv)
          (toE.eval eenv aenv) tT) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRwAtLoaded_rw_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, sbE, tbE, obE, azE, ebE, ewE, mE, kE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRwBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
          (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (sbE.eval eenv aenv)) (.lit (tbE.eval eenv aenv))
          (.lit (obE.eval eenv aenv)) (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv))
          (.lit (ewE.eval eenv aenv))
          (.lit (kE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set we := weE.eval eenv aenv
  set wm := wmE.eval eenv aenv
  set W6 : Nat := 6 * (we + wm) with hW6
  show (elabAt ResourceProof.geGadgets aenv (f + W6 + 23 + 1) eenv
    (Circ.call "gLaRwAtLoaded"
      [weE, wmE, WE, bE, gE, pE, sbE, tbE, obE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM ResourceProof.geGadgets aenv (f + W6 + 23) eenv hfind
        [weE, wmE, WE, bE, gE, pE, sbE, tbE, obE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] hm, hsub,
      show f + W6 + 23 = f + W6 + 22 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 22 = f + W6 + 21 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 21 = f + W6 + 20 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 20 = f + W6 + 19 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hla := ResourceProof.gLaRunwayAt_elab_cost (aenv := aenv) eenv lenv f
    (.add (.lit we) (.lit wm)) (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
    (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (azE.eval eenv aenv))
    (.add (.lit (azE.eval eenv aenv))
      (.add (.lit we) (.lit wm)))
    (.add (.lit (azE.eval eenv aenv))
      (.mul (.lit 2) (.add (.lit we) (.lit wm))))
    (.add (.add (.lit (azE.eval eenv aenv))
      (.mul (.lit 2) (.add (.lit we) (.lit wm))))
      (.pow (.lit 2) (.div (.add (.lit we) (.lit wm)) (.lit 2))))
    (.lit (tbE.eval eenv aenv)) (.lit (obE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
    (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl tT hTT
    (we + wm) (WE.eval eenv aenv) (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv)
    (toE.eval eenv aenv) rfl rfl rfl rfl rfl rfl hw2
  have hcf := fun (f' : Nat) ↦ geCopyFoldedWindow_elab_cost (aenv := aenv) eenv lenv f'
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (sbE.eval eenv aenv)) (.lit wm) (.lit (kE.eval eenv aenv))
    (.add (.lit (azE.eval eenv aenv))
      (.lit we)) (MapExpr.gen (.var "#i")) rfl
  refine Eq.trans (cost_seq
    (ResourceProof.copyWindowTo_elab_cost eenv lenv (f + W6 + 19) _ _ _ _ (MapExpr.gen (.var "#i"))
        rfl we rfl)
    (cost_seq (hcf (f + W6 + 16))
      (cost_seq hla
        (cost_seq (hcf (f + W6 + 14))
          (ResourceProof.copyWindowTo_elab_cost eenv lenv (f + W6 + 16) _ _ _ _ (MapExpr.gen
              (.var "#i")) rfl we
            rfl))))) ?_
  simp only [Option.some_inj, laRwCost, laRunwayCost, copyWindowCost, cfCost, cost_add_eq,
    nexpr_eval, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

/-! ### The `resource` line -/

noncomputable def rsCtxLA (dim weV wmV Wv b g p k tOffv : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf rsLA dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                    ("pieceLen", p), ("k", k), ("tOff", tOffv)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem rsLA_resource_is_the_parse :
    rsLA.resource =
      [ (ResKey.toffoli, .app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7) (.app "toffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford, .add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2)
          (.min (.var "wMul") (.sub (.app "vwWidth" [.var "bits", .var "gSep", .var "pieceLen"])
            (.mul (.var "k") (.var "wMul"))))))
          (.app "cliffLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits",
            .var "gSep", .var "pieceLen", .var "tOff"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) ] := rfl

/-- the lookup-addition's three unchanged defines, read in the source table at any context -/
theorem la_res_values (c : Ctx) (we wm Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g)
    (xg : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ))
    (hwe : c.lookupVar "wExp" = (we : ℂ)) (hwm : c.lookupVar "wMul" = (wm : ℂ))
    (hW : c.lookupVar "W" = (Wv : ℂ)) (hb : c.lookupVar "bits" = (b : ℂ))
    (hg : c.lookupVar "gSep" = (g : ℂ)) (hp : c.lookupVar "pieceLen" = (p : ℂ))
    (ht : c.lookupVar "tOff" = (tOffv : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF ResourceProof.geDefs 64 c (.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]) =
        ((toffLookupAddN (we + wm) b g p : ℕ) : ℂ) ∧
      SExpr.evalF ResourceProof.geDefs 64 c (.app "cliffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep", .var "pieceLen",
          .var "tOff"]) =
        ((cliffLookupAddN (we + wm) Wv b g p tOffv tT : ℕ) : ℂ) ∧
      SExpr.evalF ResourceProof.geDefs 64 c (.app "measLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "W"]) =
        ((measLookupAddN (we + wm) Wv : ℕ) : ℂ) := by
  have lws : ∀ f, SExpr.evalF ResourceProof.geDefs f c (.add (.var "wExp") (.var "wMul")) =
      ((we + wm : ℕ) : ℂ) := fun f ↦
    evalF_add_nat _ _ _ _ _ _ _ (xg "wExp" we hwe f) (xg "wMul" wm hwm f)
  refine ⟨?_, ?_, ?_⟩
  · exact ResourceProof.toffLookupAdd_value 60 c _ _ _ _ (we + wm) b g p hbg lws
      (xg _ _ hb) (xg _ _ hg) (xg _ _ hp)
  · exact ResourceProof.cliffLookupAdd_value 58 c _ _ _ _ _ _ (we + wm) Wv b g p tOffv tT hbg
      lws (xg _ _ hW) (xg _ _ hb) (xg _ _ hg) (xg _ _ hp) (xg _ _ ht) harrT
  · exact ResourceProof.measLookupAdd_value 60 c _ _ (we + wm) Wv lws (xg _ _ hW)

theorem gLaRwAtLoaded_rw_R_count_parsed (dim we wm Wv b g p k tOffv : Nat) (tT tB : Nat → Nat)
    (hb : 0 < b) (hg : 0 < g) (hk : k * wm ≤ vwWidthN ((b + g - 1) / g) g p) :
    specCostOK rsLA ResourceProof.geDefs 64 (rsCtxLA dim we wm Wv b g p k tOffv tT tB)
      (laRwCost we wm Wv b g p k tOffv tT) := by
  set c := rsCtxLA dim we wm Wv b g p k tOffv tT tB with hc
  have lk : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
          fun s x h f ↦ valN_var _ _ _ _ _ h
  have xg : ∀ (s : String) (x : Nat), c.lookupVar s = (x : ℂ) →
      ∀ f, SExpr.evalF ResourceProof.geDefs f c (.var s) = ((x : ℕ) : ℂ) :=
    fun s x h f ↦ valN_var _ _ _ _ _ h
  have hwe : c.lookupVar "wExp" = (we : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hwm : c.lookupVar "wMul" = (wm : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hW : c.lookupVar "W" = (Wv : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hbv : c.lookupVar "bits" = (b : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hgv : c.lookupVar "gSep" = (g : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hpv : c.lookupVar "pieceLen" = (p : ℂ) := by
    simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have hkv : c.lookupVar "k" = (k : ℂ) := by simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have htv : c.lookupVar "tOff" = (tOffv : ℂ) := by
    simp [hc, rsCtxLA, Ctx.lookupVar, ctxOf, natEnv]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxLA, Ctx.lookupArr]
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := fun j ↦ by
    simp [hc, rsCtxLA, Ctx.lookupArr]
  obtain ⟨ht, hcl, hme⟩ := la_res_values c we wm Wv b g p tOffv tT tB (by omega) xg hwe hwm hW
    hbv hgv hpv htv harrT harrB
  have hvw := vwWidth_value 60 c _ _ _ b g p hb hg (lk _ _ hbv _) (lk _ _ hgv _) (lk _ _ hpv _)
  have hmin := FormalRV.Audit.Gidney2025.ResourceProof.evalF_min_nat _ _ _ _ _ _ _ (lk _ _ hwm 64)
    (valN_sub _ _ _ _ _ _ _ hvw (evalF_mul_nat _ _ _ _ _ _ _ (lk _ _ hkv 64) (lk _ _ hwm 64)) hk)
  intro key val hmem
  rw [rsLA_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq ht
  · exact toI_of_natCast_eq (evalF_mul_nat _ _ _ _ _ 7 _ (evalF_lit_any _ _ _ _) ht)
  · exact toI_of_natCast_eq (by
      rw [evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ 2 we (evalF_lit_any _ _ _ _) (lk _ _ hwe 64))
        (evalF_mul_nat _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) hmin)) hcl]
      simp only [laRwCost, cfTrips_eq hk])
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ _)
  · exact toI_of_natCast_eq hme

/-- the `gLaRwAtLoaded` column, on the windows the multiplication uses -/
theorem gLaRwAtLoaded_rw_R_count_parsed_holds (dim we wm Wv b g p k tOffv : Nat)
    (tT tB : Nat → Nat) (hb : 0 < b) (hg : 0 < g) (hk : k * wm ≤ vwWidthN ((b + g - 1) / g) g p)
    (hw2 : 2 ≤ we + wm) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE sbE tbE obE azE ebE ewE mE kE ctE toE cbE : GExpr) (m : MapExpr)
    (hm : m.isId = true) (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = we)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wm)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hbE : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hgE : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hpE : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hkE : kE.eval env [("T", tT), ("Tbar", tB)] = k)
    (hto : toE.eval env [("T", tT), ("Tbar", tB)] = tOffv) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt ResourceProof.geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (we + wm) + 24) env
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, obE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m))
      rsLA ResourceProof.geDefs 64 (rsCtxLA dim we wm Wv b g p k tOffv tT tB) := by
  have h := gLaRwAtLoaded_rw_elab_cost env env off weE wmE WE bE gE pE sbE tbE obE azE ebE ewE mE kE
    ctE toE cbE m hm tT rfl (by rw [hwe, hwm]; exact hw2)
  rw [hwe, hwm, hW, hbE, hgE, hpE, hkE, hto] at h
  exact Meaning.SpecCost.intro h (gLaRwAtLoaded_rw_R_count_parsed dim we wm Wv b g p k tOffv tT tB
    hb hg hk)

end GERunway

#verify_clean GERunway.gLaRwAtLoaded_rw_R_count_parsed_holds
