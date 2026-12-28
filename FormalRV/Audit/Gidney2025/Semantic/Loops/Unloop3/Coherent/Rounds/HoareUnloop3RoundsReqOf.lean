import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsRow

/-!
# Coherent gUnloop3Rounds requires rebuilt from numbers

This module proves the converse of `rounds_trips`: the coherent `gUnloop3Rounds` row's parsed
`requires`, rebuilt from its numeric reading `RsNum` at any context reading the rounds' values
(`roundsReq_of`, through the per-trip block `blockU` and `blockU_of`). A caller (the reverse third
loop's top) discharges the rounds' `requires` at every amplitude table this way.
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
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody withK2_ne width_at)
open HoareUnloop3RoundLowering (ventBase halfBValues)
open HoareUnloop3RoundCells (Geometry railsS resHelpS cbB bandE)
open HoareUnloop3RoundsLowering (trip trip_ne)
open HoareUnloop3RoundsCells (withU2 u2_values withU2_ne cbU)

/-- The rounds' numeric reading. -/
structure RsNum (T : Tables) (v : String → Nat) (tanf tb : Nat → Nat) : Prop where
  W3a2 : 2 ≤ v "W3a"
  mod_p : v "modulus" = T.pr (v "i")
  p_le : T.pr (v "i") ≤ 2 ^ v "ell"
  p_two : 2 ≤ T.pr (v "i")
  ferm : T.gr (v "i") ^ (T.pr (v "i") - 1) % T.pr (v "i") = 1
  ell_le : v "ell" ≤ v "W3b" * v "w3"
  top : v "top" + CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb"
  trips : ∀ u2, u2 < v "W3a" - 2 → RdsTrip T v tanf tb u2

/-- The vent's record base, as the rounds' `∀ u2` block spells it. -/
def ventUE : SExpr :=
  ((((cbU.add ((lkwE.add ((((SExpr.var "W3a").sub (.lit 3)).sub (.var "u2")).mul owE)).add
    ((SExpr.var "W3b").mul HoareLoop3Input.stepExpr))).sub ((SExpr.var "u2").mul bw2E)).sub
    cwfE).sub l4wE)

/-- The rounds' `∀ u2` block. -/
def blockU : SProp' :=
  .and (.cmp .lt (.lit 0) (.var "W3b")) (.and (.allLt "k2" (.var "W3b") (blockBody false cbU))
  (.and (.allLt "k" ((SExpr.var "ell").add (.lit 1))
      (.and (.cmp .lt (ventUE.add (.var "k")) (.var "dim"))
        (.cmp .lt (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "k")))
          (.var "dim"))))
  (.and (.allLt "i" ((SExpr.var "ell").add (.lit 1)) (.allLt "j" ((SExpr.var "ell").add (.lit 1))
      (.cmp .ne (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
        (ventUE.add (.var "j")))))
  (.and railsS (.and (.allLt "i" ((SExpr.var "ell").add (.lit 1))
      (.allLt "k" ((SExpr.var "ell").add (.lit 1))
        (.cmp .ne (((SExpr.var "resBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "i")))
          (((SExpr.var "helpBase").add (.lit 1)).add ((SExpr.lit 3).mul (.var "k"))))))
  (.and (.allLt "k2" (.var "W3b") (blockBody true (cbB cbU)))
  (.and resHelpS (.cmp .le (cbU.add bandE) (.var "recBase")))))))))

/-- `cbU` at any context whose loop values are `v` and `u2`, at either table. -/
theorem cbU_value (de : DefEnv) (fl : Nat) (ck : Ctx) (vk : String → Nat)
    (hw : ∀ s, ck.lookupVar s = (vk s : ℂ)) :
    SExpr.evalF de fl ck cbU =
      ((vk "cb" + vk "u2" * (2 * vk "W3b" * bandWidth vk) : Nat) : ℂ) := by
  have vv (s : String) := valN_var de fl ck s (vk s) (hw s)
  have hw3 : SExpr.evalF de fl ck HoareUnloop3StepCells.widthE = ((bandWidth vk : Nat) : ℂ) := by
    unfold HoareUnloop3StepCells.widthE HoareUnloop3StepCells.lkE HoareUnloop3StepCells.ellE
      HoareUnloop3StepCells.relE bandWidth
    have hp1 : vk "w3" + 1 ≤ 2 ^ vk "w3" := Nat.lt_two_pow_self
    have hp2 : 2 * vk "w3" + 1 ≤ 2 ^ (2 * vk "w3") := Nat.lt_two_pow_self
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
          (vv "w3"))) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3")) (by omega))
        (evalF_lit_any _ _ _ 1) (by omega)))
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 5) (vv "ell")))
      (evalF_lit_any _ _ _ 5))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (valN_sub _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "w3"))
          (vv "w3") (by omega)) (evalF_lit_any _ _ _ 1) (by omega)))
  exact evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2")
    (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vv "W3b"))
    hw3))

#verify_clean cbU_value

/-- The vent's record base at a loop context. -/
theorem ventU_value (fl : Nat) (ck : Ctx) (vk : String → Nat)
    (hw : ∀ s, ck.lookupVar s = (vk s : ℂ)) (hj : 2 ≤ vk "W3a" - 1 - vk "u2")
    (htop : vk "u2" * (2 * vk "W3b" * bandWidth vk) + CWFN vk +
    HoareUnloop3RecordSource.fourthWidth vk ≤ vk "cb" + vk "u2" * (2 * vk "W3b" * bandWidth vk)) :
    SExpr.evalF l3Defs fl ck ventUE =
      ((vk "cb" + vk "u2" * (2 * vk "W3b" * bandWidth vk) +
        (lkN vk + (vk "W3a" - 3 - vk "u2") * owN vk + vk "W3b" * swN vk) -
        vk "u2" * (2 * vk "W3b" * bandWidth vk) - CWFN vk - HoareUnloop3RecordSource.fourthWidth
        vk : Nat) : ℂ) := by
  have vv (s : String) := valN_var l3Defs fl ck s (vk s) (hw s)
  have hA := evalF_add_nat _ _ _ _ _ _ _ (cbU_value l3Defs fl ck vk hw) (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (lkwE_value fl ck vk hw) (evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (evalF_lit_any _ _ _ 3) (by omega))
        (vv "u2") (by omega)) (owE_value fl ck vk hw)))
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (swE_value fl ck vk hw)))
  have hB := valN_sub _ _ _ _ _ _ _ hA
    (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2") (bw2E_value fl ck vk hw))
    (by omega)
  have hC := valN_sub _ _ _ _ _ _ _ hB (cwfE_value fl ck vk hw (by omega)) (by omega)
  exact valN_sub _ _ _ _ _ _ _ hC (l4wE_value fl ck vk hw) (by omega)

theorem blockU_calls_A : ∀ name ∈ SProp'.appsOf (blockBody false cbU), name ∈ tabNames := by
  simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
    HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
    HoareUnloop3HalfCells.slotAS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
    HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, cbU, bandE,
    HoareUnloop3HalfCells.pow2E]

theorem blockU_calls_B : ∀ name ∈ SProp'.appsOf (blockBody true (cbB cbU)), name ∈ tabNames := by
  simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
    HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
    HoareUnloop3HalfCells.slotBS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
    HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, cbB, cbU, bandE,
    HoareUnloop3HalfCells.pow2E]

/-- The rounds' `∀ u2` block at trip `u2`, from the trip's numbers. -/
theorem blockU_of {T : Tables} (fl : Nat) (ck : Ctx) (v : String → Nat) (u2 : Nat)
    (tanf tb : Nat → Nat)
    (hvu : ∀ s, ck.lookupVar s = (withU2 v u2 s : ℂ)) (Tr : RdsTrip T v tanf tb u2) :
    SProp'.holds l3Defs fl ck blockU := by
  have geo := Tr.num.geo
  have g := Tr.geo
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21⟩ := trip_all v u2 g
  have vv (s : String) := valN_var l3Defs fl ck s _ (hvu s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl ck n
  have eW : withU2 v u2 "W3b" = v "W3b" := rfl
  have vW : SExpr.evalF l3Defs fl ck (.var "W3b") = (v "W3b" : ℂ) := vv "W3b"
  have vE : SExpr.evalF l3Defs fl ck ((SExpr.var "ell").add (.lit 1)) =
      ((v "ell" + 1 : Nat) : ℂ) := evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 1)
  have hX : v "cb" + u2 * (2 * v "W3b" * bandWidth v) + 2 * v "W3b" * bandWidth v ≤
      v "recBase" := a19
  -- the vent's value at any context reading the loop values off one bound name
  have hvent (c' : Ctx) (vk : String → Nat) (hw : ∀ s, c'.lookupVar s = (vk s : ℂ))
      (e1 : vk "cb" = v "cb") (e2 : vk "u2" = u2) (e3 : vk "W3a" = v "W3a")
      (e4 : vk "W3b" = v "W3b") (e5 : vk "w3" = v "w3") (e6 : vk "ell" = v "ell")
      (e7 : vk "W4" = v "W4") (e8 : vk "w4" = v "w4") (e9 : vk "f" = v "f") :
      SExpr.evalF l3Defs fl c' ventUE = ((v "cb" + u2 * (2 * v "W3b" * bandWidth v) +
        (lkN v + (v "W3a" - 3 - u2) * owN v + v "W3b" * swN v) -
        u2 * (2 * v "W3b" * bandWidth v) - CWFN v - HoareUnloop3RecordSource.fourthWidth v :
          Nat) : ℂ) := by
    have hbw : bandWidth vk = bandWidth v := by
      unfold bandWidth; rw [e5, e6]
    have hlk : lkN vk = lkN v := by unfold lkN; rw [e5]
    have hsw : swN vk = swN v := by unfold swN; rw [e5, e6]
    have how : owN vk = owN v := by unfold owN; rw [hsw, e4, e6]
    have hcw : CWFN vk = CWFN v := by unfold CWFN; rw [hlk, how, e3, e6]
    have hl4 : HoareUnloop3RecordSource.fourthWidth vk = HoareUnloop3RecordSource.fourthWidth v := by unfold HoareUnloop3RecordSource.fourthWidth; rw [e7, e8, e9]
    have h := ventU_value fl c' vk hw (by rw [e3, e2]; exact a4) (by
      rw [e1, e2, e4, hbw, hcw, hl4]
      omega)
    rw [h, e1, e2, e3, e4, hbw, hlk, how, hsw, hcw, hl4]
  have hvB : ∀ k, k < v "ell" + 1 → (v "cb" + u2 * (2 * v "W3b" * bandWidth v) +
      (lkN v + (v "W3a" - 3 - u2) * owN v + v "W3b" * swN v) -
      u2 * (2 * v "W3b" * bandWidth v) - CWFN v - HoareUnloop3RecordSource.fourthWidth v) + k <
        v "cb" ∧
      v "top" ≤ v "cb" + u2 * (2 * v "W3b" * bandWidth v) +
      (lkN v + (v "W3a" - 3 - u2) * owN v + v "W3b" * swN v) -
      u2 * (2 * v "W3b" * bandWidth v) - CWFN v - HoareUnloop3RecordSource.fourthWidth v := by
    intro k hk
    have hmul : (v "W3a" - 3 - u2) * owN v ≤ (v "W3a" - 3) * owN v :=
      Nat.mul_le_mul_right _ (by omega)
    have hsplit : (v "W3a" - 2) * owN v = (v "W3a" - 3) * owN v + owN v := by
      rw [show v "W3a" - 2 = (v "W3a" - 3) + 1 by omega, Nat.add_mul, one_mul]
    have how : owN v = v "W3b" * swN v + v "ell" + 1 := rfl
    simp only [CWFN] at a18 ⊢
    omega
  refine ⟨holds_lt _ _ _ _ _ _ _ (lit 0) vW a3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- HalfA's blocks
  · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k2 hk2
    have hvk := k2_values ck (withU2 v u2) hvu k2
    refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ blockU_calls_A _).mp ?_
    refine blockBody_of_stepReq_at fl _ (withK2 (trip v u2) k2) (fun s hs ↦ ?_) cbU ?_ false k2
      hk2 (by simp [withK2]) (HoareUnloop3Coherent.stepReq_k2 (trip v u2) false k2
        (geo.reqA k2 hk2))
    · rw [hvk s]
      by_cases hk : s = "k2"
      · subst hk; rfl
      · rw [withK2_ne _ k2 s hk, withK2_ne _ k2 s hk, trip_eq v u2 s hs]
    · exact cbU_value gDefs fl _ _ hvk
  -- the vent's ranges
  · rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro k hk
    have hk1 := bind_values ck _ hvu "k" k
    have vk (s : String) := valN_var l3Defs fl _ s _ (hk1 s)
    have hv' := hvent _ _ hk1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨hvB1, -⟩ := hvB k hk
    refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hv' (vk "k")) (vk "dim") ?_,
      holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vk "helpBase")
        (evalF_lit_any _ _ _ 1)) (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vk "k")))
        (vk "dim") ?_⟩
    · change _ + k < v "dim"; omega
    · change v "helpBase" + 1 + 3 * k < v "dim"; omega
  · rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck _ hvu "i" i
    have vE' : SExpr.evalF l3Defs fl (ck.withVar "i" (i : ℂ)) ((SExpr.var "ell").add (.lit 1)) =
        ((v "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hi1 "ell")) (evalF_lit_any _ _ _ 1)
    rw [allLt_iff_de _ _ _ _ _ _ _ vE']
    intro j hj
    have hj1 := bind_values _ _ hi1 "j" j
    have vj (s : String) := valN_var l3Defs fl _ s _ (hj1 s)
    have hv' := hvent _ _ hj1 rfl rfl rfl rfl rfl rfl rfl rfl rfl
    obtain ⟨-, hvB2⟩ := hvB j hj
    refine holds_ne _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vj "helpBase") (evalF_lit_any _ _ _ 1))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vj "i")))
      (evalF_add_nat _ _ _ _ _ _ _ hv' (vj "j")) ?_
    change v "helpBase" + 1 + 3 * i ≠ _ + j
    omega
  -- the swap's rails
  · unfold railsS
    rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck _ hvu "i" i
    have vi (s : String) := valN_var l3Defs fl _ s _ (hi1 s)
    refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vi "resBase") (evalF_lit_any _ _ _ 1))
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vi "i")))
      (vi "dim") ?_, holds_lt _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (vi "helpBase") (evalF_lit_any _ _ _ 1))
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (vi "i")))
      (vi "dim") ?_⟩
    · change v "resBase" + 1 + 3 * i < v "dim"; omega
    · change v "helpBase" + 1 + 3 * i < v "dim"; omega
  · rw [allLt_iff_de _ _ _ _ _ _ _ vE]
    intro i hi
    have hi1 := bind_values ck _ hvu "i" i
    have vE' : SExpr.evalF l3Defs fl (ck.withVar "i" (i : ℂ)) ((SExpr.var "ell").add (.lit 1)) =
        ((v "ell" + 1 : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hi1 "ell")) (evalF_lit_any _ _ _ 1)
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
    change v "resBase" + 1 + 3 * i ≠ v "helpBase" + 1 + 3 * k
    omega
  -- HalfB's blocks
  · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
    intro k2 hk2
    have hvk := k2_values ck (withU2 v u2) hvu k2
    refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
      _ blockU_calls_B _).mp ?_
    refine blockBody_of_stepReq_at fl _ (withK2 (halfBValues (trip v u2)) k2) (fun s hs ↦ ?_)
      (cbB cbU) ?_ true k2 hk2 (by simp [withK2]) (HoareUnloop3Coherent.stepReq_k2
        (halfBValues (trip v u2)) true k2 (geo.reqB k2 hk2))
    · rw [hvk s]
      by_cases hk : s = "k2"
      · subst hk; rfl
      · rw [withK2_ne _ k2 s hk, withK2_ne _ k2 s hk]
        have e : halfBValues (trip v u2) s = trip v u2 s := by
          simp [halfBValues, HoareUnloop3RoundLowering.withCb]
        rw [e, trip_eq v u2 s hs]
    · have vg (s : String) (hs : s ≠ "k2") : SExpr.evalF gDefs fl (ck.withVar "k2" (k2 : ℂ))
          (.var s) = (withU2 v u2 s : ℂ) :=
        valN_var _ _ _ _ _ (by rw [hvk s, withK2_ne _ k2 s hs])
      exact evalF_add_nat _ _ _ _ _ _ _ (cbU_value gDefs fl _ _ hvk) (evalF_mul_nat _ _ _ _ _ _ _
        (vg "W3b" (by decide)) (width_at _ _ (withU2 v u2) (vg "w3" (by decide))
          (vg "ell" (by decide))))
  · exact holds_le _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase") (evalF_mul_nat _ _ _ _ _ _ _
      (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2)))) (vv "helpBase") a17
  · exact holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (cbU_value l3Defs fl ck _ hvu)
      (bw2E_value fl ck _ hvu)) (vv "recBase") hX

#verify_clean blockU_of

/-- The rounds' parsed `requires` from their numeric reading, at any context reading the
rounds' values and tables. -/
theorem roundsReq_of (F : Nat) (ck : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, ck.lookupVar s = (v s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, ck.lookupArr "Tbar" n = (tb n : ℂ)) (T : Tables) (hTa : T.At ck)
    (N : RsNum T v tanf tb) :
    SProp'.holds l3Defs (roundFuel F v) ck draftRounds.requires := by
  set fl := roundFuel F v with hfl
  have vv (s : String) := valN_var l3Defs fl ck s (v s) (hv s)
  have lit (n : Nat) := evalF_lit_any l3Defs fl ck n
  have hW2 := N.W3a2
  have hbd : SExpr.evalF l3Defs fl ck ((SExpr.var "W3a").sub (.lit 2)) =
      ((v "W3a" - 2 : Nat) : ℂ) := valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) hW2
  -- the trips' blocks
  have hU : SProp'.holds l3Defs fl ck (.allLt "u2" ((SExpr.var "W3a").sub (.lit 2)) blockU) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ hbd]
    intro u2 hu2
    exact blockU_of fl _ v u2 tanf tb (u2_values ck v hv u2) (N.trips u2 hu2)
  -- the prime
  have hfl2 : fl = (fl - 3) + 3 := by
    unfold roundFuel FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel at hfl; omega
  have hpv : SExpr.evalF l3Defs fl ck (.app "pAt" [.var "i"]) = ((T.pr (v "i") : Nat) : ℂ) := by
    rw [evalF_nt _ _ _ (by simp [SExpr.appsOf, ntNames]), show fl = (fl - 2) + 2 by omega]
    exact pAt_app_value _ ck (.var "i") (v "i") (valN_var _ _ _ _ _ (hv "i")) T.pr hTa.1
  have e5 : SProp'.holds l3Defs fl ck (.cmp .eq (.app "powMod" [.app "gpAt" [.var "i"],
      .sub (.app "pAt" [.var "i"]) (.lit 1), .app "pAt" [.var "i"]]) (.lit 1)) := by
    refine (holds_defEnv_congr gDefs l3Defs ntNames nt_agree nt_closed fl _
      (by simp [SProp'.appsOf, SExpr.appsOf, ntNames]) _).mp ?_
    rw [hfl2]
    exact HoarePrimeArithmetic.source_prime_unit_power _ ck (v "i") (hv "i") T.pr T.gr hTa.1
      hTa.2.1 (by have := N.p_two; omega) N.ferm
  -- the trips' round values and half tables
  have hT : SProp'.holds l3Defs fl ck (.allLt "u2" ((SExpr.var "W3a").sub (.lit 2))
      (.and (.allLt "k" (.var "W3b") (.allLt "addr" pow2wE roundValBody))
        (.allLt "k2" (.var "W3b") tripTables))) := by
    rw [allLt_iff_de _ _ _ _ _ _ _ hbd]
    intro u2 hu2
    have Tr := N.trips u2 hu2
    have hvu := u2_values ck v hv u2
    have hj : 2 ≤ withU2 v u2 "W3a" - 1 - withU2 v u2 "u2" := (Tr.num.geo.reqA 0 Tr.num.geo.pos).j2
    have vW : SExpr.evalF l3Defs fl (ck.withVar "u2" (u2 : ℂ)) (.var "W3b") = (v "W3b" : ℂ) :=
      valN_var _ _ _ _ _ (by rw [hvu "W3b"]; rfl)
    refine ⟨?_, ?_⟩
    · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
      intro k hk
      have hk1 := bind_values _ (withU2 v u2) hvu "k" k
      have hp2 : SExpr.evalF l3Defs fl ((ck.withVar "u2" (u2 : ℂ)).withVar "k" (k : ℂ)) pow2wE =
          ((2 ^ (2 * v "w3") : Nat) : ℂ) :=
        valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ 2)
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
          (valN_var _ _ _ _ _ (by rw [hk1 "w3"]; rfl)))
      rw [allLt_iff_de _ _ _ _ _ _ _ hp2]
      intro addr ha
      have hk2 := bind_values _ _ hk1 "addr" addr
      have hf : fl = (F + 2 * v "W3b" + 3) +
          AnfFold.anfFuel (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr"
          addr "w3")
            (Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr "ell" + 1)
            (2 ^ (2 * Symbolic.Env.update (Symbolic.Env.update (withU2 v u2) "k" k) "addr" addr
              "w3")) + 9 := by
        simp only [hfl, roundFuel, FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel,
          Symbolic.Env.update, withU2]; simp; omega
      rw [hf]
      exact roundVal_write _ _ _ tanf hk2
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n) T hTa
        (by simp only [Symbolic.Env.update, withU2]; simp; have := N.p_two; omega) hj
        (Tr.num.valA k hk addr ha) (Tr.num.valB k hk addr ha)
    · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
      intro k2 hk2
      have hvk := k2_values _ (withU2 v u2) hvu k2
      refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed fl
        _ tripTables_calls _).mp ?_
      have hf : fl = FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel (F + 2 * v "W3b" + 9)
        (withK2 (withU2 v u2) k2) := rfl
      rw [hf]
      obtain ⟨r1, r2, r3, r4⟩ := Tr.num.tabs k2 hk2
      exact tripTables_of _ _ (withK2 (withU2 v u2) k2) tanf tb hvk
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using ht n)
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using hb n) k2 (by simp [withK2])
        hk2 hj Tr.num.mod_le ⟨r1, r2, r3, r4⟩
  have htop : SProp'.holds l3Defs fl ck
      (.cmp .le (((SExpr.var "top").add cwfE).add l4wE) (.var "cb")) :=
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "top")
      (cwfE_value fl ck v hv hW2)) (l4wE_value fl ck v hv)) (vv "cb") N.top
  exact ⟨holds_le _ _ _ _ _ _ _ (lit 2) (vv "W3a") hW2, hU,
    holds_eq _ _ _ _ _ _ _ (vv "modulus") hpv N.mod_p,
    holds_le _ _ _ _ _ _ _ hpv (valN_pow _ _ _ _ _ 2 _ (lit 2) (vv "ell")) N.p_le,
    holds_le _ _ _ _ _ _ _ (vv "ell") (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3b") (vv "w3")) N.ell_le,
    holds_le _ _ _ _ _ _ _ (lit 2) hpv N.p_two, e5, hT, htop⟩

#verify_clean roundsReq_of

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
