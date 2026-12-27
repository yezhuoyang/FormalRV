import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundReqOf
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecRs
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3RoundsCells

/-!
# Coherent gUnloop3Rounds requires read trip by trip

This module reads the coherent `gUnloop3Rounds` row's parsed `requires` trip by trip as the round's numbers
(`RoundNum`, `RdGeo` at the trip's values, collected in `RdsTrip`; `rounds_trips`), from which `roundReq_of`
rebuilds the round's own parsed `requires` at any context reading the trip's values.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic (gpAt_app_value powMod_app_value)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody withK2_ne width_at)
open HoareUnloop3RoundCells (Geometry geometry_of_pieces railsS resHelpS cbB bandE)
open HoareUnloop3RoundsLowering (trip trip_ne)
open HoareUnloop3RoundsCells (withU2 u2_values withU2_ne cbU)

/-- One trip of the rounds loop, as the round's numbers at the trip's values. -/
structure RdsTrip (T : Tables) (v : String → Nat) (tanf tb : Nat → Nat) (u2 : Nat) : Prop where
  num : RoundNum T (trip v u2) tanf tb
  geo : RdGeo (trip v u2)

theorem trip_eq (v : String → Nat) (u2 : Nat) (s : String) (hs : s ≠ "cb") :
    trip v u2 s = withU2 v u2 s := by
  by_cases hu : s = "u2"
  · subst s; rfl
  · rw [trip_ne v u2 s hu hs, withU2_ne v u2 s hu]

/-- The rounds' `requires`, read trip by trip. -/
theorem rounds_trips (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftRounds.requires) :
    2 ≤ v "W3a" ∧ ∀ u2, u2 < v "W3a" - 2 → RdsTrip T v tanf tb u2 := by
  obtain ⟨hW, hU, e1, e2, e3, e4, e5, hTr, htop⟩ := hr
  set fl := roundFuel F v with hfl
  have vv (s : String) := valN_var l3Defs fl c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl c n
  have hW2 : 2 ≤ v "W3a" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "W3a") hW
  have hbd : SExpr.evalF l3Defs fl c ((SExpr.var "W3a").sub (.lit 2)) =
      ((v "W3a" - 2 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW2
  rw [allLt_iff_de _ _ _ _ _ _ _ hbd] at hU hTr
  -- the shared numbers
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hfl3 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1
  have hp2 : 2 ≤ T.pr (v "i") := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hpv e4
  have hferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1 := by
    have hpw : SExpr.evalF l3Defs fl c (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) =
        ((T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") : Nat) : ℂ) := by
      rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl3]
      have vi : SExpr.evalF gDefs (fl - 3 + 1) c (.var "i") = (v "i" : ℂ) :=
        valN_var _ _ _ _ _ (hv "i")
      have vp := pAt_app_value (fl - 3) c (.var "i") (v "i") vi T.pr hT.1
      exact powMod_app_value (fl - 3 + 2) c _ _ _ (T.gr (v "i")) (T.pr (v "i") - 1)
        (T.pr (v "i")) (gpAt_app_value (fl - 3) c (.var "i") (v "i") vi T.gr hT.2.1)
        (valN_sub _ _ _ _ _ _ 1 vp (evalF_lit_any _ _ _ _) (by omega)) vp (by omega)
    exact eq_of_holds _ _ _ _ _ _ _ hpw (evalF_lit_any _ _ _ 1) e5
  have hmodp := eq_of_holds _ _ _ _ _ _ _ (vv "modulus") hpv e1
  have hple := le_of_holds _ _ _ _ _ _ _ hpv
    (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (vv "ell")) e2
  have hell := le_of_holds _ _ _ _ _ _ _ (vv "ell")
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")) e3
  have hmod : v "modulus" ≤ 2 ^ v "ell" := by omega
  change SProp'.holds l3Defs fl c (.cmp .le (((SExpr.var "top").add cwfE).add l4wE) (.var "cb"))
    at htop
  have htopN : v "top" + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" :=
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "top")
      (cwfE_value fl c v hv hW2)) (l4wE_value fl c v hv)) (vv "cb") htop
  -- each trip's geometry, from the trip's pieces
  have geoAt : ∀ u2, u2 < v "W3a" - 2 → Geometry (trip v u2) := by
    intro u2 hu2
    obtain ⟨h1, hA, -, -, h5, -, hB, h8, h9⟩ := hU u2 hu2
    have tr (p : SProp') (hp : ∀ name ∈ SProp'.appsOf p, name ∈ tabNames)
        (h : SProp'.holds l3Defs fl (c.withVar "u2" (u2 : ℂ)) p) :
        SProp'.holds gDefs fl (c.withVar "u2" (u2 : ℂ)) p :=
      (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl p hp _).mpr h
    have hvu := u2_values c v hv u2
    have vu (s : String) (hs : s ≠ "u2") :
        SExpr.evalF gDefs fl (c.withVar "u2" (u2 : ℂ)) (.var s) = (v s : ℂ) :=
      valN_var _ _ _ _ _ (by rw [hvu s, withU2_ne v u2 s hs])
    have vuu : SExpr.evalF gDefs fl (c.withVar "u2" (u2 : ℂ)) (.var "u2") = (u2 : ℂ) :=
      valN_var _ _ _ _ _ (hvu "u2")
    have litu (n : Nat) := evalF_lit_any gDefs fl (c.withVar "u2" (u2 : ℂ)) n
    have hcb0 : SExpr.evalF gDefs fl (c.withVar "u2" (u2 : ℂ)) cbU =
        ((v "cb" + u2 * (2 * v "W3b" * bandWidth v) : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (vu "cb" (by decide)) (evalF_mul_nat _ _ _ _ _ _ _ vuu
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (litu 2) (vu "W3b" (by decide)))
          (width_at fl _ v (vu "w3" (by decide)) (vu "ell" (by decide)))))
    have hcbE : ∀ k2 : Nat, SExpr.evalF gDefs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k2"
        (k2 : ℂ)) cbU = ((v "cb" + u2 * (2 * v "W3b" * bandWidth v) : Nat) : ℂ) := by
      intro k2
      have hvk := k2_values _ (withU2 v u2) hvu k2
      have vk (s : String) (hs : s ≠ "k2") (hs' : s ≠ "u2") :
          SExpr.evalF gDefs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) (.var s) =
            (v s : ℂ) :=
        valN_var _ _ _ _ _ (by rw [hvk s, withK2_ne _ k2 s hs, withU2_ne v u2 s hs'])
      have vku : SExpr.evalF gDefs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ))
          (.var "u2") = (u2 : ℂ) :=
        valN_var _ _ _ _ _ (by rw [hvk "u2", withK2_ne _ k2 "u2" (by decide)]; rfl)
      have litk (n : Nat) := evalF_lit_any gDefs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k2" (k2 : ℂ)) n
      exact evalF_add_nat _ _ _ _ _ _ _ (vk "cb" (by decide) (by decide)) (evalF_mul_nat _ _ _ _ _ _ _ vku
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (litk 2)
          (vk "W3b" (by decide) (by decide)))
          (width_at fl _ v (vk "w3" (by decide) (by decide)) (vk "ell" (by decide) (by decide)))))
    exact geometry_of_pieces fl _ (withU2 v u2) hvu cbU _ hcbE hcb0 (trip v u2) rfl
      (fun s hs ↦ trip_eq v u2 s hs)
      (tr _ (by simp [SProp'.appsOf, SExpr.appsOf]) h1)
      (tr _ (by
        simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
          HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
          HoareUnloop3HalfCells.slotAS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
          HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, cbU, bandE,
          HoareUnloop3HalfCells.pow2E]) hA)
      (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, railsS]) h5)
      (tr _ (by
        simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
          HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
          HoareUnloop3HalfCells.slotBS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
          HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, cbB, cbU, bandE,
          HoareUnloop3HalfCells.pow2E]) hB)
      (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, resHelpS]) h8)
      (tr _ (by simp [SProp'.appsOf, SExpr.appsOf, bandE, cbU, HoareUnloop3StepCells.widthE,
        HoareUnloop3StepCells.lkE, HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE]) h9)
  refine ⟨hW2, fun u2 hu2 ↦ ?_⟩
  have g := geoAt u2 hu2
  have hdl : v "dlogBase" + 3 * (v "W3a" * v "w3") ≤ v "resBase" := by
    have g0 := geoAt 0 (by omega)
    have h := (g0.reqA 0 g0.pos).dlog_res
    change v "dlogBase" + 3 * (v "W3a" - 1 - 0 + 1) * v "w3" ≤ v "resBase" at h
    rw [show v "W3a" - 1 - 0 + 1 = v "W3a" by omega, Nat.mul_assoc] at h
    exact h
  -- the trip's round values and half tables
  obtain ⟨erv, eht⟩ := hTr u2 hu2
  have hvu := u2_values c v hv u2
  have hj : 2 ≤ withU2 v u2 "W3a" - 1 - withU2 v u2 "u2" := (g.reqA 0 g.pos).j2
  have vW : SExpr.evalF l3Defs fl (c.withVar "u2" (u2 : ℂ)) (.var "W3b") = (v "W3b" : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hvu "W3b", withU2_ne v u2 "W3b" (by decide)])
  change SProp'.holds l3Defs fl _ (.allLt "k" (.var "W3b") (.allLt "addr" pow2wE roundValBody))
    at erv
  change SProp'.holds l3Defs fl _ (.allLt "k2" (.var "W3b") tripTables) at eht
  rw [allLt_iff_de _ _ _ _ _ _ _ vW] at erv eht
  have vals (k : Nat) (hk : k < v "W3b") (addr : Nat) (ha : addr < 2 ^ (2 * v "w3")) := by
    have hk1 := bind_values _ (withU2 v u2) hvu "k" k
    have hp2 : SExpr.evalF l3Defs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k" (k : ℂ)) pow2wE =
        ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (valN_var _ _ _ _ _ (by simpa [withU2, Symbolic.Env.update] using! hk1 "w3")))
    have h1 := erv k hk
    rw [allLt_iff_de _ _ _ _ _ _ _ hp2] at h1
    have h2 := h1 addr ha
    have hk2 := bind_values _ _ hk1 "addr" addr
    have hf : fl = (F + 2 * v "W3b" + 3) +
        AnfFold.anfFuel (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "w3")
          (Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "ell" + 1)
          (2 ^ (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "w3")) + 9 := by
      simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel, Symbolic.Env.update, withU2]; simp; omega
    rw [hf] at h2
    have r := roundVal_read _ _ (Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr) tanf hk2
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n) T hT
      (by simp only [Symbolic.Env.update, withU2]; simp; omega)
      (by simpa [Symbolic.Env.update] using! hj) h2
    simp only [tAk, tBk, Symbolic.Env.update, withU2] at r
    simpa using! r
  have hN : RoundNum T (trip v u2) tanf tb := by
    refine ⟨g, hmodp, hple, hp2, hferm, hell, hmod, fun k2 hk2 ↦ ?_, fun k hk addr ha ↦ ?_,
      fun k hk addr ha ↦ ?_⟩
    · have hvk := k2_values _ (withU2 v u2) hvu k2
      have h := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
        _ tripTables_calls _).mpr (eht k2 hk2)
      have hf : fl = FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 9) (withK2 (withU2 v u2) k2) := rfl
      rw [hf] at h
      have r := (tabsAt_of_tripTables _ _ (withK2 (withU2 v u2) k2) tanf tb hvk
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n) k2 (by simp [withK2])
        (by simpa [withK2, withU2] using! hk2) (by simpa [withK2] using! hj) h).2
      obtain ⟨r1, r2, r3, r4⟩ := r
      exact ⟨r1, r2, r3, r4⟩
    · have := (vals k hk addr ha).1
      simpa [tAk, trip] using! this
    · have := (vals k hk addr ha).2
      simpa [tBk, trip] using! this
  have htopT : trip v u2 "top" + trip v u2 "u2" * (2 * trip v u2 "W3b" * bandWidth (trip v u2)) +
      CWFN (trip v u2) + HoareUnloop3RecordSource.fourthWidth (trip v u2) ≤ trip v u2 "cb" := by
    change v "top" + u2 * (2 * v "W3b" * bandWidth v) + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤
      v "cb" + u2 * (2 * v "W3b" * bandWidth v)
    omega
  exact ⟨hN, ⟨hlay_of_round _ tanf tb g hN, g.res_help, htopT, g.band_rec,
    by simpa [trip] using! hdl⟩⟩

#verify_clean rounds_trips

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
