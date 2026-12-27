import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsMembers
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecTp
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Composition.HoareUnloop3TopCells

/-!
# Coherent gUnloop3 requires read as numbers

This module reads the coherent `gUnloop3` row's parsed `requires` as numbers (`TopNum`, `top_num`): the
production layout (`TopLayout`, so every trip's geometry by `geometry_of_top`), the rounds' numbers (the
trips' table values and laws), and the closing vent's table and ANF law.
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
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody withK2_ne)
open HoareUnloop3RoundCells (Geometry)
open HoareUnloop3RoundsLowering (trip trip_ne)
open HoareUnloop3RoundsCells (withU2 u2_values withU2_ne)
open HoareUnloop3TopCells (TopLayout geometry_of_top)

/-- The top's numeric reading. -/
structure TopNum (T : Tables) (v : String → Nat) (tanf tb : Nat → Nat) : Prop where
  lay : TopLayout v
  rs : RsNum T v tanf tb
  ventVal : ∀ addr < 2 ^ (2 * v "w3"),
    AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "ventC") addr (2 ^ (2 * v "w3")) =
      T.gr (v "i") ^ addr % T.pr (v "i")
  ventBar : ∀ b < v "ell" + 1, ∀ lo < 2 ^ v "w3", ∀ hi < 2 ^ v "w3",
    (tb (v "ventC" * 4096 + b * 2 ^ v "w3" + lo)).testBit hi =
      (tanf (v "ventC" + lo + 2 ^ v "w3" * hi)).testBit b

/-- The top's `requires`, as numbers. -/
theorem top_num (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At c)
    (hr : SProp'.holds l3Defs (roundFuel F v) c draftTop.requires) : TopNum T v tanf tb := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -,
    e1, e2, e3, e4, e5, ev1, ev2, hT, htop⟩ := hr
  set fl := roundFuel F v with hfl
  have vv (s : String) := valN_var l3Defs fl c s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl c n
  have hW3a : 2 ≤ v "W3a" := le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "W3a") h3
  have hp2 := valN_pow l3Defs fl c _ _ 2 (2 * v "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have hw3 : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have hrelv : SExpr.evalF l3Defs fl c HoareUnloop3StepCells.relE =
      ((2 * (2 ^ v "w3" - v "w3" - 1) : Nat) : ℂ) :=
    evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
      (valN_pow _ _ _ _ _ _ _ (lit 2) (vv "w3")) (vv "w3") (by omega)) (lit 1) (by omega))
  have lay : TopLayout v := ⟨le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "w3") h2, hW3a,
    lt_of_holds _ _ _ _ _ _ _ (lit 0) (vv "W3b") h4,
    le_of_holds _ _ _ _ _ _ _ (lit 2) (vv "modulus") h5,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "D") (lit 2)))) (vv "resBase") h6,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "helpBase") h7,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "addrBase") h8,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW3a)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "W3b"))
          (widthE_l3 fl c v hv))))
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "ell"))) (lit 2)) hrelv) (vv "recBase") h11,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW3a) (vv "W3b")))
      (lit 2)) (vv "recTop") h12,
    le_of_holds _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h13,
    le_of_holds _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3a") (vv "w3")) (vv "D") h14,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")))) (vv "helpBase") h15,
    le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h16,
    le_of_holds _ _ _ _ _ _ _ (vv "top") (vv "cb") h17⟩
  have G' := geometry_of_top v lay
  -- the prime
  have hfl2 : fl = (fl - 2) + 2 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hfl3 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl c (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl2]
    exact pAt_app_value _ c (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hTa.1
  have hpt : 2 ≤ T.pr (v "i") := le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) hpv e4
  have hferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1 := by
    have hpw : SExpr.evalF l3Defs fl c (.app "powMod" [.app "gpAt" [.var "i"],
        .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) =
        ((T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") : Nat) : ℂ) := by
      rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), hfl3]
      have vi : SExpr.evalF gDefs (fl - 3 + 1) c (.var "i") = (v "i" : ℂ) :=
        valN_var _ _ _ _ _ (hv "i")
      have vp := pAt_app_value (fl - 3) c (.var "i") (v "i") vi T.pr hTa.1
      exact powMod_app_value (fl - 3 + 2) c _ _ _ (T.gr (v "i")) (T.pr (v "i") - 1)
        (T.pr (v "i")) (gpAt_app_value (fl - 3) c (.var "i") (v "i") vi T.gr hTa.2.1)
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
      (cwfE_value fl c v hv hW3a)) (l4wE_value fl c v hv)) (vv "cb") htop
  -- the trips
  have hbd : SExpr.evalF l3Defs fl c ((SExpr.var "W3a").sub (.lit 2)) =
      ((v "W3a" - 2 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW3a
  rw [allLt_iff_de _ _ _ _ _ _ _ hbd] at hT
  have trips : ∀ u2, u2 < v "W3a" - 2 → RdsTrip T v tanf tb u2 := by
    intro u2 hu2
    have g := G'.rounds u2 hu2
    obtain ⟨erv, eht⟩ := hT u2 hu2
    have hvu := u2_values c v hv u2
    have hj : 2 ≤ withU2 v u2 "W3a" - 1 - withU2 v u2 "u2" := (g.reqA 0 g.pos).j2
    have vW : SExpr.evalF l3Defs fl (c.withVar "u2" (u2 : ℂ)) (.var "W3b") = (v "W3b" : ℂ) :=
      valN_var _ _ _ _ _ (by rw [hvu "W3b", withU2_ne v u2 "W3b" (by decide)])
    change SProp'.holds l3Defs fl _ (.allLt "k" (.var "W3b") (.allLt "addr" pow2wE
      roundValBody)) at erv
    change SProp'.holds l3Defs fl _ (.allLt "k2" (.var "W3b") tripTables) at eht
    rw [allLt_iff_de _ _ _ _ _ _ _ vW] at erv eht
    have vals (k : Nat) (hk : k < v "W3b") (addr : Nat) (ha : addr < 2 ^ (2 * v "w3")) := by
      have hk1 := bind_values _ (withU2 v u2) hvu "k" k
      have hp2' : SExpr.evalF l3Defs fl ((c.withVar "u2" (u2 : ℂ)).withVar "k" (k : ℂ)) pow2wE =
          ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
        valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
          (valN_var _ _ _ _ _ (by simpa [withU2, Symbolic.Env.update] using! hk1 "w3")))
      have h1 := erv k hk
      rw [allLt_iff_de _ _ _ _ _ _ _ hp2'] at h1
      have h2 := h1 addr ha
      have hk2 := bind_values _ _ hk1 "addr" addr
      have hf : fl = (F + 2 * v "W3b" + 3) +
          AnfFold.anfFuel (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "w3")
            (Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "ell" + 1)
            (2 ^ (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "w3")) + 9 := by
        simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel, Symbolic.Env.update, withU2]; simp; omega
      rw [hf] at h2
      have r := roundVal_read _ _ (Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr) tanf
        hk2 (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n) T hTa
        (by simp only [Symbolic.Env.update, withU2]; simp; omega)
        (by simpa [Symbolic.Env.update] using! hj) h2
      simp only [tAk, tBk, Symbolic.Env.update, withU2] at r
      simpa using! r
    have hN : RoundNum T (trip v u2) tanf tb := by
      refine ⟨g, hmodp, hple, hpt, hferm, hell, hmod, fun k2 hk2 ↦ ?_, fun k hk addr ha ↦ ?_,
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
    have htopT : trip v u2 "top" + trip v u2 "u2" * (2 * trip v u2 "W3b" *
        bandWidth (trip v u2)) + CWFN (trip v u2) + HoareUnloop3RecordSource.fourthWidth (trip v u2) ≤ trip v u2 "cb" := by
      change v "top" + u2 * (2 * v "W3b" * bandWidth v) + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤
        v "cb" + u2 * (2 * v "W3b" * bandWidth v)
      omega
    have hdl : trip v u2 "dlogBase" + 3 * (trip v u2 "W3a" * trip v u2 "w3") ≤
        trip v u2 "resBase" := by
      change v "dlogBase" + 3 * (v "W3a" * v "w3") ≤ v "resBase"
      have := lay.dlog_res; have := lay.windows_D; omega
    exact ⟨hN, ⟨hlay_of_round _ tanf tb g hN, g.res_help, htopT, g.band_rec, hdl⟩⟩
  -- the closing vent's table
  have ventVal : ∀ addr < 2 ^ (2 * v "w3"),
      AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "ventC") addr (2 ^ (2 * v "w3")) =
        T.gr (v "i") ^ addr % T.pr (v "i") := by
    change SProp'.holds l3Defs fl c (.allLt "addr" pow2wE (.cmp .eq
      (.app "lookupVal" (lvArgs (.var "ventC"))) (.app "lookup3cVal" [.var "i", .var "addr"])))
      at ev1
    have hpw : SExpr.evalF l3Defs fl c pow2wE = ((2 ^ (2 * v "w3") : Nat) : ℂ) := hp2
    rw [allLt_iff_de _ _ _ _ _ _ _ hpw] at ev1
    intro addr ha
    have hA := ev1 addr ha
    set ca := c.withVar "addr" (addr : ℂ)
    have hva := bind_values c v hv "addr" addr
    have va (f : Nat) (s : String) := valN_var l3Defs f ca s _ (hva s)
    set K := AnfFold.anfFuel (2 * v "w3") (v "ell" + 1) (2 ^ (2 * v "w3")) with hK
    have hfK : fl = (F + 2 * v "W3b" + 3 + 7) + K + 2 := by
      simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel]; omega
    have hLV : SExpr.evalF l3Defs fl ca (.app "lookupVal" (lvArgs (.var "ventC"))) =
        ((AnfFold.anfFoldN tanf (2 * v "w3") (v "ell" + 1) (v "ventC") addr
          (2 ^ (2 * v "w3")) : Nat) : ℂ) := by
      rw [show fl = (fl - 1) + 1 by omega,
        FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ ca "lookupVal" _
          [.lit (2 * v "w3"), .lit (v "ell" + 1), .lit (v "ventC"), .lit addr] (by
          simp only [lvArgs, List.map_cons, List.map_nil, evalF_lit_any]
          rw [evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (va _ "w3"),
            evalF_add_nat _ _ _ _ _ _ _ (va _ "ell") (evalF_lit_any _ _ _ 1), va _ "ventC", va _ "addr"]
          simp [Symbolic.Env.update]),
        show fl - 1 + 1 = (F + 2 * v "W3b" + 3 + 7) + K + 2 by omega]
      have hta : ∀ n, ca.lookupArr "Tanf" n = (tanf n : ℂ) := fun n ↦ by
        simpa [ca, Ctx.withVar, Ctx.lookupArr] using! ht n
      exact lookupVal_l3 tanf _ _ _ _ _ ca hta
    have hC : SExpr.evalF l3Defs fl ca (.app "lookup3cVal" [.var "i", .var "addr"]) =
        ((T.gr (v "i") ^ addr % T.pr (v "i") : Nat) : ℂ) := by
      rw [evalF_l3n _ _ _ (by simp [SExpr.appsOf, l3Names]), show fl = (fl - 4) + 4 by omega]
      exact HoareLoop3Values.lookup3c_app_value _ ca _ _ (v "i") addr
        (valN_var _ _ _ _ _ (by rw [hva "i"]; simp [Symbolic.Env.update]))
        (valN_var _ _ _ _ _ (by rw [hva "addr"]; simp [Symbolic.Env.update])) T hTa (by omega)
    exact eq_of_holds _ _ _ _ _ _ _ hLV hC hA
  -- the closing vent's ANF law
  have ventBar : ∀ b < v "ell" + 1, ∀ lo < 2 ^ v "w3", ∀ hi < 2 ^ v "w3",
      (tb (v "ventC" * 4096 + b * 2 ^ v "w3" + lo)).testBit hi =
        (tanf (v "ventC" + lo + 2 ^ v "w3" * hi)).testBit b := by
    rw [allLt_iff_de _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1))] at ev2
    intro b hb' lo hlo hi hhi
    have hvb := bind_values c v hv "b" b
    have h1 := ev2 b hb'
    rw [allLt_iff_de _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hvb "w3")))] at h1
    have h2 := h1 lo hlo
    have hvl := bind_values _ _ hvb "mL" lo
    rw [allLt_iff_de _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ (hvl "w3")))] at h2
    have h3 := h2 hi hhi
    have hvh := bind_values _ _ hvl "mH" hi
    set cc := ((c.withVar "b" (b : ℂ)).withVar "mL" (lo : ℂ)).withVar "mH" (hi : ℂ)
    have lv (s : String) (n : Nat)
        (hs : Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update v "b" b) "mL" lo) "mH" hi s = n) (f : Nat) :
        SExpr.evalF gDefs f cc (.var s) = (n : ℂ) := valN_var gDefs f cc s n ((hvh s).trans
          (by rw [hs]))
    have htc : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ) := fun n ↦ by
      simpa [cc, Ctx.withVar, Ctx.lookupArr] using! ht n
    have hbc : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ) := fun n ↦ by
      simpa [cc, Ctx.withVar, Ctx.lookupArr] using! hb n
    have h3' := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl _
      (by simp [SProp'.appsOf, SExpr.appsOf, tabNames]) _).mpr h3
    rw [show fl = (fl - 1) + 1 by omega] at h3'
    exact (vent_atom_iff (fl - 1) cc (v "w3") (v "ventC") b lo hi tanf tb htc hbc
      (.var "ventC") (.var "b") (.var "mL") (.var "mH") (.var "w3")
      (lv "ventC" _ (by simp [Symbolic.Env.update]) _) (lv "w3" _ (by simp [Symbolic.Env.update]) _)
      (lv "b" _ (by simp [Symbolic.Env.update]) _) (lv "mL" _ (by simp [Symbolic.Env.update]) _)
      (lv "mH" _ (by simp [Symbolic.Env.update]) _)).mp h3'
  exact ⟨lay, ⟨hW3a, hmodp, hple, hpt, hferm, hell, htopN, trips⟩, ventVal, ventBar⟩

#verify_clean top_num

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
