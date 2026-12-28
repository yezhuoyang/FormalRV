import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundFacts

/-!
# Coherent gUnloop3Round requires rebuilt from numbers

This module proves the converse of `round_num` and `rdGeo_of`: the coherent `gUnloop3Round` row's
parsed `requires`, rebuilt from its numeric reading at any context reading the round's values
(`roundReq_of`, with `roundVal_write` the converse of `roundVal_read`). A caller (the rounds loop)
discharges the round's `requires` at every amplitude table this way.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody)
open HoareUnloop3RoundLowering (ventBase halfBValues)
open HoareUnloop3RoundCells (Geometry railsS resHelpS cbB bandE)

/-! ### A trip's block at any spelled record base -/

/-- `blockBody_of_stepReq` at a record base spelled by any expression `cbE`: the context may
bind `cb` to anything, `cbE` supplies the trip's base. -/
theorem blockBody_of_stepReq_at (F : Nat) (ck : Ctx) (w : String → Nat)
    (hw : ∀ s, s ≠ "cb" → ck.lookupVar s = (w s : ℂ)) (cbE : SExpr)
    (hcbE : SExpr.evalF gDefs F ck cbE = (w "cb" : ℂ)) (high : Bool) (k2 : Nat)
    (hk2 : k2 < w "W3b") (hk2v : w "k2" = k2) (h : StepReq (trip w high k2)) :
    SProp'.holds gDefs F ck (blockBody high cbE) := by
  have vv (s : String) (hs : s ≠ "cb") := valN_var gDefs F ck s (w s) (hw s hs)
  have vk : SExpr.evalF gDefs F ck (.var "k2") = (k2 : ℂ) := by
    rw [vv "k2" (by decide), hk2v]
  have lit (n : Nat) := evalF_lit_any gDefs F ck n
  have hwd := HoareUnloop3HalfCells.width_at F ck w (vv "w3" (by decide)) (vv "ell" (by decide))
  have hp2 := valN_pow gDefs F ck _ _ 2 (2 * w "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3" (by decide)))
  have hcb : SExpr.evalF gDefs F ck (HoareUnloop3HalfCells.cbK cbE) =
      ((w "cb" + k2 * bandWidth w : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ hcbE (evalF_mul_nat _ _ _ _ _ _ _ vk hwd)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  simp only [HoareUnloop3HalfLowering.trip_j, HoareUnloop3HalfLowering.trip_k,
    HoareUnloop3HalfLowering.trip_cb] at h4 h5 h11 h13 h14 h16
  have hbw : bandWidth (trip w high k2) = bandWidth w :=
    HoareUnloop3HalfCells.bandWidth_trip w high k2
  rw [hbw] at h6 h11
  have hj : SExpr.evalF gDefs F ck HoareUnloop3HalfCells.jS =
      ((w "W3a" - 1 - w "u2" : Nat) : ℂ) := by
    have : 2 ≤ w "W3a" - 1 - w "u2" := h4
    exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a" (by decide)) (lit 1)
      (by omega)) (vv "u2" (by decide)) (by omega)
  have hk' : SExpr.evalF gDefs F ck HoareUnloop3HalfCells.kS = ((w "W3b" - 1 - k2 : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3b" (by decide)) (lit 1) (by omega)) vk
      (by omega)
  have e_rt : trip w high k2 "recTop" = w "recTop" := rfl
  have e_dim : trip w high k2 "dim" = w "dim" := rfl
  rw [e_rt] at h11 h12 h17
  rw [e_dim] at h10 h17
  have hslot : ∃ sN : Nat, SExpr.evalF gDefs F ck (HoareUnloop3HalfCells.slotS high) = (sN : ℂ) ∧
      trip w high k2 "rOff" = sN - (w "cb" + k2 * bandWidth w) := by
    cases high
    · refine ⟨w "recBase" + (w "W3a" - 2) * w "W3b", evalF_add_nat _ _ _ _ _ _ _
        (vv "recBase" (by decide)) (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
          (vv "W3a" (by decide)) (lit 2) (by omega)) (vv "W3b" (by decide))), rfl⟩
    · refine ⟨w "recBase" + (w "W3a" - 3 - w "u2") * w "W3b" + w "W3b" - 1 - k2, ?_, rfl⟩
      exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase" (by decide)) (evalF_mul_nat _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a" (by decide)) (lit 3)
            (by omega)) (vv "u2" (by decide)) (by omega)) (vv "W3b" (by decide))))
          (vv "W3b" (by decide))) (lit 1) (by omega)) vk (by
          have : 0 < bandWidth w := HoareUnloop3HalfCells.bandWidth_pos w h1
          rw [HoareUnloop3HalfLowering.trip_cb] at h12
          simp only [HoareUnloop3HalfLowering.trip] at h6 h12
          omega)
  obtain ⟨sN, hsN, hroff⟩ := hslot
  rw [hroff] at h6 h12
  rw [HoareUnloop3HalfLowering.trip_cb] at h12
  have hpos : 0 < bandWidth w := HoareUnloop3HalfCells.bandWidth_pos w h1
  have hsub : SExpr.evalF gDefs F ck ((HoareUnloop3HalfCells.slotS high).sub
      (HoareUnloop3HalfCells.cbK cbE)) = ((sN - (w "cb" + k2 * bandWidth w) : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ hsN hcb (by omega)
  refine ⟨holds_le _ _ _ _ _ _ _ (lit 2) (vv "ell" (by decide)) h1,
    holds_lt _ _ _ _ _ _ _ (lit 0) (vv "w3" (by decide)) h2,
    holds_le _ _ _ _ _ _ _ (lit 2) (vv "modulus" (by decide)) h3,
    holds_le _ _ _ _ _ _ _ (lit 2) hj h4,
    holds_lt _ _ _ _ _ _ _ hk' (vv "W3b" (by decide)) h5,
    holds_le _ _ _ _ _ _ _ hwd hsub h6,
    holds_le _ _ _ _ _ _ _ (vv "dlogBase" (by decide)) (vv "helpBase" (by decide)) h7,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase" (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3)
      (evalF_add_nat _ _ _ _ _ _ _ (vv "ell" (by decide)) (lit 2))))
      (vv "addrBase" (by decide)) h8,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase" (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3" (by decide)))) (vv "ppBase" (by decide)) h9,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase" (by decide)) hp2)
      (vv "dim" (by decide)) h10,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcb
        (HoareUnloop3HalfCells.lk_at F _ (w "w3") (vv "w3" (by decide))))
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) (vv "ell" (by decide)))) (lit 5))
        (HoareUnloop3HalfCells.rel_at F _ (w "w3") (vv "w3" (by decide))))
      (vv "recTop" (by decide)) (by
        have hB : 2 * (2 ^ (2 * w "w3") - 2 * w "w3" - 1) + 5 * w "ell" + 5 +
            2 * (2 ^ w "w3" - w "w3" - 1) = bandWidth w := rfl
        omega),
    holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcb hsub) (vv "recTop" (by decide)) h12,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase" (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hj (lit 1)))
        (vv "w3" (by decide)))) (vv "resBase" (by decide)) h13,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase" (by decide))
      (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hk' (lit 1)))
        (vv "w3" (by decide)))) (vv "helpBase" (by decide)) h14,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase" (by decide)) hp2)
      (vv "top" (by decide)) h15,
    holds_le _ _ _ _ _ _ _ (vv "top" (by decide)) hcb h16,
    holds_le _ _ _ _ _ _ _ (vv "recTop" (by decide)) (vv "dim" (by decide)) h17⟩

theorem blockBodyB_cb_calls : ∀ name ∈ SProp'.appsOf (blockBody true (cbB (.var "cb"))),
    name ∈ tabNames := by
  simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
    HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
    HoareUnloop3HalfCells.slotBS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
    HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, HoareUnloop3HalfCells.pow2E, cbB]

#verify_clean blockBody_of_stepReq_at

/-! ### The vent's first argument -/

/-- The vent's record base, as the round's `requires` spells it. -/
def ventVE : SExpr :=
  ((((SExpr.var "cb").add ((lkwE.add ((((SExpr.var "W3a").sub (.lit 3)).sub (.var "u2")).mul
    owE)).add ((SExpr.var "W3b").mul HoareLoop3Input.stepExpr))).sub
    ((SExpr.var "u2").mul bw2E)).sub cwfE).sub l4wE

section vent
variable (fl : Nat) (ck : Ctx) (w : String → Nat) (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
include hw

theorem owE_value : SExpr.evalF l3Defs fl ck owE = ((owN w : Nat) : ℂ) :=
  evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
    (valN_var _ _ _ _ _ (hw "W3b")) (swE_value fl ck w hw)) (valN_var _ _ _ _ _ (hw "ell")))
    (evalF_lit_any _ _ _ 1)

theorem ventVE_value (hj : 2 ≤ w "W3a" - 1 - w "u2")
    (htop : w "top" + w "u2" * (2 * w "W3b" * bandWidth w) + CWFN w +
    HoareUnloop3RecordSource.fourthWidth w ≤ w "cb") :
    SExpr.evalF l3Defs fl ck ventVE = ((ventBase w : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hw s)
  have hA : SExpr.evalF l3Defs fl ck ((SExpr.var "cb").add ((lkwE.add ((((SExpr.var "W3a").sub
      (.lit 3)).sub (.var "u2")).mul owE)).add ((SExpr.var "W3b").mul HoareLoop3Input.stepExpr))) =
      ((w "cb" + (lkN w + (w "W3a" - 3 - w "u2") * owN w + w "W3b" * swN w) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (lkwE_value fl ck w hw) (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vv "W3a") (evalF_lit_any _ _ _ 3) (by omega)) (vv "u2") (by omega))
        (owE_value fl ck w hw))) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (swE_value fl ck w hw)))
  have hB := valN_sub _ _ _ _ _ _ _ hA
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2") (bw2E_value fl ck w hw))
    (by omega)
  have hC := valN_sub _ _ _ _ _ _ _ hB (cwfE_value fl ck w hw (by omega)) (by omega)
  have hD := valN_sub _ _ _ _ _ _ _ hC (l4wE_value fl ck w hw) (by omega)
  rw [ventVE, hD]
  rfl

end vent

#verify_clean ventVE_value

/-! ### The round values, written back -/

/-- The round-values body from numbers (the converse of `roundVal_read`). -/
theorem roundVal_write (G : Nat) (ck : Ctx) (w : String → Nat) (tanf : Nat → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ)) (T : Tables) (hT : T.At ck)
    (hp1 : 1 < T.pr (w "i")) (hj : 2 ≤ w "W3a" - 1 - w "u2")
    (hA : AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) (tAk w (w "k") + 2 ^ (2 * w "w3"))
        (w "addr") (2 ^ (2 * w "w3")) =
      l3iN T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr"))
    (hB : AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) (tBk w (w "k") + 2 ^ (2 * w "w3"))
        (w "addr") (2 ^ (2 * w "w3")) =
      (T.pr (w "i") - HoareLoop3TableAgreement.contribution T (w "w3") (w "i")
      (w "W3a" - 1 - w "u2") (w "k") (w "addr")) % T.pr (w "i")) :
    SProp'.holds l3Defs
      (G + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1) (2 ^ (2 * w "w3")) + 9) ck
      roundValBody := by
  set K := AnfFold.anfFuel (2 * w "w3") (w "ell" + 1) (2 ^ (2 * w "w3")) with hK
  have vv (f : Nat) (s : String) := valN_var l3Defs f ck s (w s) (hw s)
  have lit (f n : Nat) := evalF_lit_any l3Defs f ck n
  have hp2 (f : Nat) : SExpr.evalF l3Defs f ck pow2wE = ((2 ^ (2 * w "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit f 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "w3"))
  have hjE (f : Nat) : SExpr.evalF l3Defs f ck jE = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv f "W3a") (lit f 1) (by omega)) (vv f "u2")
      (by omega)
  have htA (f : Nat) : SExpr.evalF l3Defs f ck tAkE =
      ((tAk w (w "k") + 2 ^ (2 * w "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv f "tOff") (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (hjE f) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "W3b"))) (vv f "k"))) (hp2 f)))
      (hp2 f)
  have htB (f : Nat) : SExpr.evalF l3Defs f ck tBkE =
      ((tBk w (w "k") + 2 ^ (2 * w "w3") : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv f "tOff") (evalF_mul_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ (hjE f) (evalF_mul_nat _ _ _ _ _ _ _ (lit f 2) (vv f "W3b")))
        (vv f "W3b")) (vv f "k"))) (hp2 f))) (hp2 f)
  have hLV (te : SExpr) (tv : Nat) (hte : ∀ f, SExpr.evalF l3Defs f ck te = (tv : ℂ)) :
      SExpr.evalF l3Defs (G + K + 9) ck (.app "lookupVal" (lvArgs te)) =
        ((AnfFold.anfFoldN tanf (2 * w "w3") (w "ell" + 1) tv (w "addr") (2 ^ (2 * w "w3")) :
          Nat) : ℂ) := by
    rw [show G + K + 9 = (G + K + 8) + 1 by omega,
      FormalRV.Examples.Lookup.LookupGeneric.evalF_app_congr l3Defs _ ck "lookupVal" _
        [.lit (2 * w "w3"), .lit (w "ell" + 1), .lit tv, .lit (w "addr")] (by
        simp only [lvArgs, List.map_cons, List.map_nil, evalF_lit_any, hte, vv _ "addr"]
        rw [evalF_mul_nat _ _ _ _ _ _ _ (lit _ 2) (vv _ "w3"),
          evalF_add_nat _ _ _ _ _ _ _ (vv _ "ell") (lit _ 1)]),
      show (G + K + 8) + 1 = (G + 7) + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1)
        (2 ^ (2 * w "w3")) + 2 by omega]
    exact lookupVal_l3 tanf _ _ _ _ _ ck ht
  have hInv : SExpr.evalF l3Defs (G + K + 9) ck (.app "lookup3aInvVal" l3Args) =
      ((l3iN T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k") (w "addr") : Nat) : ℂ) := by
    rw [show G + K + 9 = (G + K + 3) + 6 by omega]
    exact lookup3aInv_app_value _ ck _ _ _ _ _ _ _ _ _ _ (vv _ "w3") (vv _ "i") (hjE _)
      (vv _ "k") (vv _ "addr") T hT hp1
  have hp (f : Nat) : SExpr.evalF l3Defs (f + 2) ck (.app "pAt" [.var "i"]) =
      ((T.pr (w "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames])]
    exact pAt_app_value f ck (.var "i") (w "i") (valN_var _ _ _ _ _ (hw "i")) T.pr hT.1
  have hL3 : SExpr.evalF l3Defs (G + K + 9) ck (.app "lookup3aVal" l3Args) =
      ((HoareLoop3TableAgreement.contribution T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k")
      (w "addr") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames, l3Args, jE]),
      show G + K + 9 = (G + K + 5) + 4 by omega]
    have e (s : String) : SExpr.evalF gDefs (G + K + 5 + 3) ck (.var s) = (w s : ℂ) :=
      valN_var _ _ _ _ _ (hw s)
    have hjg : SExpr.evalF gDefs (G + K + 5 + 3) ck jE = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) :=
      valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (e "W3a") (evalF_lit_any _ _ _ 1) (by omega))
        (e "u2") (by omega)
    exact HoareLoop3Values.lookup3a_app_value _ ck _ _ _ _ _ _ _ _ _ _ (e "w3") (e "i") hjg
      (e "k") (e "addr") T hT hp1
  have hpr := hp1
  have hlt : HoareLoop3TableAgreement.contribution T (w "w3") (w "i") (w "W3a" - 1 - w "u2") (w "k")
    (w "addr") ≤ T.pr (w "i") :=
    (Nat.mod_lt _ (by omega)).le
  refine ⟨holds_eq _ _ _ _ _ _ _ (hLV _ _ htA) hInv hA,
    holds_eq _ _ _ _ _ _ _ (hLV _ _ htB) ?_ hB⟩
  exact valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (by
      rw [show G + K + 9 = (G + K + 7) + 2 by omega]; exact hp _)
    hL3 hlt)
    (by rw [show G + K + 9 = (G + K + 7) + 2 by omega]; exact hp _) (by omega)

#verify_clean roundVal_write

/-! ### The whole `requires` -/

theorem halfB_k2_values (ck : Ctx) (w : String → Nat) (hv : ∀ s, ck.lookupVar s = (w s : ℂ))
    (k2 : Nat) : ∀ s, s ≠ "cb" →
      (ck.withVar "k2" (k2 : ℂ)).lookupVar s = (withK2 (halfBValues w) k2 s : ℂ) := by
  intro s hs
  rw [k2_values ck w hv k2 s]
  by_cases hk : s = "k2"
  · subst hk; rfl
  · rw [HoareUnloop3HalfCells.withK2_ne _ k2 s hk, HoareUnloop3HalfCells.withK2_ne _ k2 s hk]
    simp [halfBValues, HoareUnloop3RoundLowering.withCb]

/-- The round's parsed `requires` from its numeric reading, at any context reading the round's
values and tables. -/
theorem roundReq_of (F : Nat) (ck : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, ck.lookupVar s = (w s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, ck.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hT : T.At ck)
    (hN : RoundNum T w tanf tb) (g : RdGeo w) :
    SProp'.holds l3Defs (roundFuel F w) ck draftRound.requires := by
  have geo := hN.geo
  have hh := g.hl.all
  have L := rlink_of w g
  have hlo := L.vent_lo
  have hhi := L.vent_hi
  have htop := g.top_ok
  have hdl := g.dlog_ok
  have hbr := g.band_rec
  have hrh := g.res_help2
  set fl := roundFuel F w with hfl
  have vv (s : String) := valN_var l3Defs fl ck s (w s) (hv s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl ck n
  have vW := vv "W3b"
  have vE : SExpr.evalF l3Defs fl ck ((SExpr.var "ell").add (.lit 1)) = ((w "ell" + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)
  have hj : 2 ≤ w "W3a" - 1 - w "u2" := hh.2.2.2.2.1
  -- the two halves' blocks
  have cA : SProp'.holds l3Defs fl ck
      (.allLt "k2" (.var "W3b") (blockBody false (.var "cb"))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k2 hk2
    have hvk := k2_values ck w hv k2
    refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ blockBody_calls _).mp ?_
    exact blockBody_of_stepReq _ _ (withK2 w k2) hvk false k2 (by simpa [withK2] using hk2)
      (by simp [withK2]) (HoareUnloop3Coherent.stepReq_k2 w false k2 (geo.reqA k2 hk2))
  have cB : SProp'.holds l3Defs fl ck
      (.allLt "k2" (.var "W3b") (blockBody true (cbB (.var "cb")))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k2 hk2
    have hvk := halfB_k2_values ck w hv k2
    have hvk' := k2_values ck w hv k2
    refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ blockBodyB_cb_calls _).mp ?_
    have vg (s : String) (hs : s ≠ "k2") : SExpr.evalF gDefs fl (ck.withVar "k2" (k2 : ℂ))
        (.var s) = (w s : ℂ) :=
      valN_var _ _ _ _ _ (by rw [hvk' s, HoareUnloop3HalfCells.withK2_ne w k2 s hs])
    refine blockBody_of_stepReq_at _ _ (withK2 (halfBValues w) k2) hvk (cbB (.var "cb")) ?_ true
      k2 (by simpa [withK2, halfBValues, HoareUnloop3RoundLowering.withCb] using hk2)
      (by simp [withK2]) (HoareUnloop3Coherent.stepReq_k2 (halfBValues w) true k2
        (geo.reqB k2 hk2))
    have e : withK2 (halfBValues w) k2 "cb" = w "cb" + w "W3b" * bandWidth w := rfl
    rw [e]
    exact evalF_add_nat _ _ _ _ _ _ _ (vg "cb" (by decide)) (evalF_mul_nat _ _ _ _ _ _ _
      (vg "W3b" (by decide)) (HoareUnloop3HalfCells.width_at _ _ w (vg "w3" (by decide))
        (vg "ell" (by decide))))
  -- the vent and swap ranges
  have c3 : SProp'.holds l3Defs fl ck (.allLt "k" ((SExpr.var "ell").add (.lit 1))
      (.and (.cmp .lt (ventVE.add (.var "k")) (.var "dim"))
        (.cmp .lt (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "k")))
          (.var "dim")))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro k hk
    have hk1 := bind_values ck w hv "k" k
    have vk (s : String) := valN_var l3Defs fl _ s _ (hk1 s)
    have hvb : ventBase (Symbolic.Env.update w "k" k) = ventBase w := by
      simp [ventBase, Symbolic.Env.update, bandWidth]
    have hvw := ventVE_value fl _ _ hk1 (by simpa [Symbolic.Env.update] using hj)
      (by simpa [Symbolic.Env.update, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN,
      bandWidth] using htop)
    rw [hvb] at hvw
    have ek : Symbolic.Env.update w "k" k "k" = k := by simp [Symbolic.Env.update]
    have e (s : String) (hs : s ≠ "k") : Symbolic.Env.update w "k" k s = w s := by
      simp [Symbolic.Env.update, hs]
    refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hvw (vk "k")) (vk "dim") ?_,
      holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vk "helpBase")
        (evalF_lit_any _ _ _ 1)) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vk "k")))
        (vk "dim") ?_⟩
    · rw [ek, e "dim" (by decide)]; omega
    · rw [ek, e "dim" (by decide), e "helpBase" (by decide)]
      exact (geo.rails_dim k hk).2
  have c4 : SProp'.holds l3Defs fl ck (.allLt "i" ((SExpr.var "ell").add (.lit 1))
      (.allLt "j" ((SExpr.var "ell").add (.lit 1))
        (.cmp .ne (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
          (ventVE.add (.var "j"))))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck w hv "i" i
    have vE' : SExpr.evalF l3Defs fl (ck.withVar "i" (i : ℂ)) ((SExpr.var "ell").add (.lit 1)) =
        ((w "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using hi1 "ell"))
        (evalF_lit_any _ _ _ 1)
    rw [allLt_iff_de _ _ _ _ _ _ _ vE']
    intro j hj'
    have hj1 := bind_values _ _ hi1 "j" j
    have vj (s : String) := valN_var l3Defs fl _ s _ (hj1 s)
    set w2 := Symbolic.Env.update (Symbolic.Env.update w "i" i) "j" j
    have hvb : ventBase w2 = ventBase w := by simp [w2, ventBase, Symbolic.Env.update, bandWidth]
    have hvw := ventVE_value fl _ w2 hj1 (by simpa [w2, Symbolic.Env.update] using hj)
      (by simpa [w2, Symbolic.Env.update, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN,
      bandWidth] using htop)
    rw [hvb] at hvw
    have ei : w2 "i" = i := by simp [w2, Symbolic.Env.update]
    have ej : w2 "j" = j := by simp [w2, Symbolic.Env.update]
    have eh : w2 "helpBase" = w "helpBase" := by simp [w2, Symbolic.Env.update]
    refine holds_ne _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vj "helpBase") (evalF_lit_any _ _ _ 1))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vj "i")))
      (evalF_add_nat _ _ _ _ _ _ _ hvw (vj "j")) ?_
    rw [ei, ej, eh]
    omega
  have c5 : SProp'.holds l3Defs fl ck railsS := by
    unfold railsS
    rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck w hv "i" i
    have vi (s : String) := valN_var l3Defs fl _ s _ (hi1 s)
    have e (s : String) (hs : s ≠ "i") : Symbolic.Env.update w "i" i s = w s := by
      simp [Symbolic.Env.update, hs]
    have ei : Symbolic.Env.update w "i" i "i" = i := by simp [Symbolic.Env.update]
    refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vi "resBase") (evalF_lit_any _ _ _ 1))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vi "i")))
      (vi "dim") ?_, holds_lt _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vi "helpBase") (evalF_lit_any _ _ _ 1))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vi "i")))
      (vi "dim") ?_⟩
    · rw [ei, e "resBase" (by decide), e "dim" (by decide)]; exact (geo.rails_dim i hi).1
    · rw [ei, e "helpBase" (by decide), e "dim" (by decide)]; exact (geo.rails_dim i hi).2
  have c6 : SProp'.holds l3Defs fl ck (.allLt "i" ((SExpr.var "ell").add (.lit 1))
      (.allLt "k" ((SExpr.var "ell").add (.lit 1))
        (.cmp .ne (((SExpr.var "resBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
          (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "k")))))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck w hv "i" i
    have vE' : SExpr.evalF l3Defs fl (ck.withVar "i" (i : ℂ)) ((SExpr.var "ell").add (.lit 1)) =
        ((w "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _
        (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using hi1 "ell"))
        (evalF_lit_any _ _ _ 1)
    rw [allLt_iff_de _ _ _ _ _ _ _ vE']
    intro k hk
    have hk1 := bind_values _ _ hi1 "k" k
    have vk (s : String) := valN_var l3Defs fl _ s _ (hk1 s)
    refine holds_ne _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vk "resBase") (evalF_lit_any _ _ _ 1))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vk "i")))
      (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (vk "helpBase") (evalF_lit_any _ _ _ 1))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vk "k"))) ?_
    simp only [Symbolic.Env.update]
    simp
    omega
  have c8 : SProp'.holds l3Defs fl ck resHelpS :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "helpBase") geo.res_help
  have c9 : SProp'.holds l3Defs fl ck (.cmp .le ((SExpr.var "cb").add bandE) (.var "recBase")) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (bw2E_value fl ck w hv))
      (vv "recBase") hbr
  -- the prime
  have hfl2 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl ck (.app "pAt" [.var "i"]) = ((T.pr (w "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), show fl = (fl - 2) + 2 by omega]
    exact pAt_app_value _ ck (.var "i") (w "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hT.1
  have e5 : SProp'.holds l3Defs fl ck (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
      .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) (.lit 1)) := by
    refine (holds_defEnv_congr gDefs l3Defs ntNames nt_agree nt_closed fl _
      (by simp [SProp'.appsOf, SExpr.appsOf, ntNames]) _).mp ?_
    rw [hfl2]
    exact HoarePrimeArithmetic.source_prime_unit_power _ ck (w "i") (hv "i") T.pr T.gr hT.1
      hT.2.1 (by have := hN.p_two; omega) hN.ferm
  -- the round values and the halves' tables
  have hp2 : SExpr.evalF l3Defs fl ck pow2wE = ((2 ^ (2 * w "w3") : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ 2 _ (lit 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have erv : SProp'.holds l3Defs fl ck
      (.allLt "k" (.var "W3b") (.allLt "addr" pow2wE roundValBody)) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k hk
    have hk1 := bind_values ck w hv "k" k
    have hp2' : SExpr.evalF l3Defs fl (ck.withVar "k" (k : ℂ)) pow2wE =
        ((2 ^ (2 * w "w3") : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (valN_var _ _ _ _ _ (by simpa [Symbolic.Env.update] using hk1 "w3")))
    rw [allLt_iff_de _ _ _ _ _ _ _ hp2']
    intro addr ha
    have hk2 := bind_values _ _ hk1 "addr" addr
    have hf : fl = (F + 2 * w "W3b" + 3) +
        AnfFold.anfFuel (2 * Symbolic.Env.update (Symbolic.Env.update w "k" k) "addr" addr "w3")
          (Symbolic.Env.update (Symbolic.Env.update w "k" k) "addr" addr "ell" + 1)
          (2 ^ (2 * Symbolic.Env.update (Symbolic.Env.update w "k" k) "addr" addr "w3")) + 9 := by
      simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel,
        Symbolic.Env.update]; simp; omega
    rw [hf]
    have eA := hN.valA k hk addr ha
    have eB := hN.valB k hk addr ha
    refine roundVal_write _ _ (Symbolic.Env.update (Symbolic.Env.update w "k" k) "addr" addr)
      tanf hk2 (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n) T hT
      (by simp only [Symbolic.Env.update]; simp; have := hN.p_two; omega)
      (by simpa [Symbolic.Env.update] using hj) ?_ ?_
    · simpa [tAk, Symbolic.Env.update] using eA
    · simpa [tBk, Symbolic.Env.update] using eB
  have eht : SProp'.holds l3Defs fl ck (.allLt "k2" (.var "W3b") tripTables) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k2 hk2
    have hvk := k2_values ck w hv k2
    refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ tripTables_calls _).mp ?_
    have hf : fl = FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel (F + 2 * w "W3b" + 9)
      (withK2 w k2) := rfl
    rw [hf]
    exact tripTables_of _ _ (withK2 w k2) tanf tb hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n)
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using hb n) k2 (by simp [withK2])
      (by simpa [withK2] using hk2) (by simpa [withK2] using hj)
      (by simpa [withK2] using hN.mod_le) (tabsAt_k2 w tanf tb k2 (hN.tabs k2 hk2))
  -- the two new conjuncts
  have etop : SProp'.holds l3Defs fl ck (.cmp .le topE (.var "cb")) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv "top") (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2")
        (bw2E_value fl ck w hv))) (cwfE_value fl ck w hv (by omega))) (l4wE_value fl ck w hv))
      (vv "cb") htop
  have edl : SProp'.holds l3Defs fl ck (.cmp .le dlogRegE (.var "resBase")) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3a") (vv "w3"))))
      (vv "resBase") hdl
  exact ⟨holds_lt _ _ _ _ _ _ _ (lit 0) vW geo.pos, cA, c3, c4, c5, c6, cB, c8, c9,
    holds_eq _ _ _ _ _ _ _ (vv "modulus") hpv hN.mod_p,
    holds_le _ _ _ _ _ _ _ hpv (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "ell")) hN.p_le,
    holds_le _ _ _ _ _ _ _ (vv "ell") (evalF_mul_nat _ _ _ _ _ _ _ vW (vv "w3")) hN.ell_le,
    holds_le _ _ _ _ _ _ _ (lit 2) hpv hN.p_two, e5, erv, eht, etop, edl⟩

#verify_clean roundReq_of

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
