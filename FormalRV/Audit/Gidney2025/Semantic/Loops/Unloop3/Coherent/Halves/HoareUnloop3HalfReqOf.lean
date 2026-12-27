import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3HalfBFacts
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecB

/-!
# A half's parsed requires rebuilt from numeric facts

This module proves the converse of `HoareUnloop3HalfCells.block_req`: a half's parsed per-trip block
`blockBody high (.var "cb")` holds at a context whose values are the half's, given the step's numeric layout
at that trip (`blockBody_of_stepReq`). With the table laws (`TabsAt`, `tripTables_of`) this rebuilds a half's
parsed `requires` at a caller's call context (`halfReq_of`); the caller supplies only numeric facts read from
its own `requires`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (bandWidth width_value)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (StepReq withK2 k2_values blockBody jS kS slotS slotAS slotBS cbK
  pow2E lk_at rel_at width_at)

/-- The per-trip block from the step's layout at the trip. -/
theorem blockBody_of_stepReq (F : Nat) (ck : Ctx) (w : String → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ)) (high : Bool) (k2 : Nat) (hk2 : k2 < w "W3b")
    (hk2v : w "k2" = k2) (h : StepReq (trip w high k2)) :
    SProp'.holds gDefs F ck (blockBody high (.var "cb")) := by
  have vv (s : String) := valN_var gDefs F ck s (w s) (hw s)
  have vk : SExpr.evalF gDefs F ck (.var "k2") = (k2 : ℂ) := by rw [vv "k2", hk2v]
  have lit (n : Nat) := evalF_lit_any gDefs F ck n
  have hwd := width_at F ck w (vv "w3") (vv "ell")
  have hp2 := valN_pow gDefs F ck _ _ 2 (2 * w "w3") (lit 2)
    (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))
  have hcb : SExpr.evalF gDefs F ck (cbK (.var "cb")) = ((w "cb" + k2 * bandWidth w : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vv "cb") (evalF_mul_nat _ _ _ _ _ _ _ vk hwd)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  simp only [HoareUnloop3HalfLowering.trip_j, HoareUnloop3HalfLowering.trip_k,
    HoareUnloop3HalfLowering.trip_cb] at h4 h5 h11 h13 h14 h16
  have hbw : bandWidth (trip w high k2) = bandWidth w :=
    HoareUnloop3HalfCells.bandWidth_trip w high k2
  rw [hbw] at h6 h11
  have hj : SExpr.evalF gDefs F ck jS = ((w "W3a" - 1 - w "u2" : Nat) : ℂ) := by
    have : 2 ≤ w "W3a" - 1 - w "u2" := h4
    exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 1) (by omega)) (vv "u2")
      (by omega)
  have hk' : SExpr.evalF gDefs F ck kS = ((w "W3b" - 1 - k2 : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3b") (lit 1) (by omega)) vk (by omega)
  have e_rt : trip w high k2 "recTop" = w "recTop" := rfl
  have e_dim : trip w high k2 "dim" = w "dim" := rfl
  rw [e_rt] at h11 h12 h17
  rw [e_dim] at h10 h17
  have hslot : ∃ sN : Nat, SExpr.evalF gDefs F ck (slotS high) = (sN : ℂ) ∧
      trip w high k2 "rOff" = sN - (w "cb" + k2 * bandWidth w) := by
    cases high
    · refine ⟨w "recBase" + (w "W3a" - 2) * w "W3b", evalF_add_nat _ _ _ _ _ _ _ (vv "recBase")
        (evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 2) (by omega))
          (vv "W3b")), rfl⟩
    · refine ⟨w "recBase" + (w "W3a" - 3 - w "u2") * w "W3b" + w "W3b" - 1 - k2, ?_, rfl⟩
      exact valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (vv "recBase") (evalF_mul_nat _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (vv "W3a") (lit 3) (by omega))
            (vv "u2") (by omega)) (vv "W3b"))) (vv "W3b")) (lit 1) (by omega)) vk (by
          have : 0 < bandWidth w := HoareUnloop3HalfCells.bandWidth_pos w h1
          rw [HoareUnloop3HalfLowering.trip_cb] at h12
          simp only [HoareUnloop3HalfLowering.trip] at h6 h12
          omega)
  obtain ⟨sN, hsN, hroff⟩ := hslot
  rw [hroff] at h6 h12
  rw [HoareUnloop3HalfLowering.trip_cb] at h12
  have hpos : 0 < bandWidth w := HoareUnloop3HalfCells.bandWidth_pos w h1
  have hsub : SExpr.evalF gDefs F ck ((slotS high).sub (cbK (.var "cb"))) =
      ((sN - (w "cb" + k2 * bandWidth w) : Nat) : ℂ) :=
    valN_sub _ _ _ _ _ _ _ hsN hcb (by omega)
  refine ⟨holds_le _ _ _ _ _ _ _ (lit 2) (vv "ell") h1,
    holds_lt _ _ _ _ _ _ _ (lit 0) (vv "w3") h2,
    holds_le _ _ _ _ _ _ _ (lit 2) (vv "modulus") h3,
    holds_le _ _ _ _ _ _ _ (lit 2) hj h4,
    holds_lt _ _ _ _ _ _ _ hk' (vv "W3b") h5,
    holds_le _ _ _ _ _ _ _ hwd hsub h6,
    holds_le _ _ _ _ _ _ _ (vv "dlogBase") (vv "helpBase") h7,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "helpBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ (vv "ell") (lit 2))))
      (vv "addrBase") h8,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "addrBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) (vv "w3"))) (vv "ppBase") h9,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "dim") h10,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcb (lk_at F _ (w "w3") (vv "w3")))
        (evalF_mul_nat _ _ _ _ _ _ _ (lit 5) (vv "ell"))) (lit 5)) (rel_at F _ (w "w3") (vv "w3")))
      (vv "recTop") (by
        have hB : 2 * (2 ^ (2 * w "w3") - 2 * w "w3" - 1) + 5 * w "ell" + 5 +
            2 * (2 ^ w "w3" - w "w3" - 1) = bandWidth w := rfl
        omega),
    holds_lt _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ hcb hsub) (vv "recTop") h12,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hj (lit 1)))
        (vv "w3"))) (vv "resBase") h13,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "resBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) (evalF_add_nat _ _ _ _ _ _ _ hk' (lit 1)))
        (vv "w3"))) (vv "helpBase") h14,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "ppBase") hp2) (vv "top") h15,
    holds_le _ _ _ _ _ _ _ (vv "top") hcb h16,
    holds_le _ _ _ _ _ _ _ (vv "recTop") (vv "dim") h17⟩

#verify_clean blockBody_of_stepReq

/-! ### The table laws and the whole `requires` -/

/-- A trip's two table bases, at any context reading the trip's values. -/
theorem tripTE_value (high : Bool) (f : Nat) (cc : Ctx) (w : String → Nat) (k2 : Nat)
    (hcc : ∀ s, s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"] → cc.lookupVar s = (w s : ℂ))
    (hk2v : w "k2" = k2) (hk2 : k2 < w "W3b") (hj : 2 ≤ w "W3a" - 1 - w "u2") :
    SExpr.evalF gDefs f cc (if high then tripTEB else tripTEA) =
      (HoareUnloop3HalfLowering.trip w high k2 "tOff" : ℂ) := by
  have e (s : String) (hs : s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"]) :=
    valN_var gDefs f cc s _ (hcc s hs)
  have eW3a := e "W3a" (by simp)
  have eu2 := e "u2" (by simp)
  have eW3b := e "W3b" (by simp)
  have ek := e "k2" (by simp)
  rw [hk2v] at ek
  have hjv := valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ eW3a (evalF_lit_any gDefs f cc 1)
    (by omega)) eu2 (by omega)
  have hp2 := pow2E_value gDefs f cc (w "w3") (e "w3" (by simp))
  cases high
  · rw [trip_tOff_false]
    unfold tripTEA
    refine evalF_add_nat _ _ _ _ _ _ _ (e "tOff" (by simp)) ?_
    exact evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_mul_nat _ _ _ _ _ _ _ hjv (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) eW3b)) eW3b)
        (evalF_lit_any _ _ _ 1) (by omega)) ek (by omega))) hp2
  · rw [trip_tOff_true]
    unfold tripTEB
    refine evalF_add_nat _ _ _ _ _ _ _ (e "tOff" (by simp)) ?_
    exact evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hjv
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) eW3b)) eW3b) eW3b)
        (evalF_lit_any _ _ _ 1) (by omega)) ek (by omega))) hp2

/-- Both halves' table laws at one trip. -/
structure TabsAt (w : String → Nat) (tanf tb : Nat → Nat) (k2 : Nat) : Prop where
  tabA : TabNum w tanf (HoareUnloop3HalfLowering.trip w false k2 "tOff")
  ventA : VentNum w tanf tb (HoareUnloop3HalfLowering.trip w false k2 "tOff")
  tabB : TabNum w tanf (HoareUnloop3HalfLowering.trip w true k2 "tOff")
  ventB : VentNum w tanf tb (HoareUnloop3HalfLowering.trip w true k2 "tOff")

/-- The per-trip table conjunct from the numeric table laws. -/
theorem tripTables_of (F : Nat) (ck : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hw : ∀ s, ck.lookupVar s = (w s : ℂ))
    (ht : ∀ n, ck.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, ck.lookupArr "Tbar" n = (tb n : ℂ)) (k2 : Nat) (hk2v : w "k2" = k2)
    (hk2 : k2 < w "W3b") (hj : 2 ≤ w "W3a" - 1 - w "u2") (hmod : w "modulus" ≤ 2 ^ w "ell")
    (h : TabsAt w tanf tb k2) :
    SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck tripTables := by
  have hm : SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck modLe :=
    holds_le _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hw "modulus"))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hw "ell"))) hmod
  have tab (high : Bool) (T : Nat) (hT : T = HoareUnloop3HalfLowering.trip w high k2 "tOff")
      (hn : TabNum w tanf T) :
      SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck (tabAddr (if high then tripTEB else tripTEA)) :=
    (tabAddr_iff F ck w tanf hw ht hmod _ T (fun f a ↦ by
      rw [hT]
      exact tripTE_value high f _ w k2 (fun s hs ↦ by
        have := bind_values ck w hw "addr" a s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this)
        hk2v hk2 hj)).mpr hn
  have vent (high : Bool) (T : Nat) (hT : T = HoareUnloop3HalfLowering.trip w high k2 "tOff")
      (hn : VentNum w tanf tb T) :
      SProp'.holds gDefs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w) ck (ventLaw (if high then tripTEB else tripTEA)) := by
    have hf : FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F w = (F + AnfFold.anfFuel (2 * w "w3") (w "ell" + 1)
        (2 ^ (2 * w "w3")) + 2) + 1 := by unfold FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
    rw [hf]
    exact (ventLaw_iff _ ck w tanf tb hw ht hb _ T (fun f k b lo hi ↦ by
      rw [hT]
      exact tripTE_value high f _ w k2 (fun s hs ↦ by
        have := bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values ck w hw "cube" k)
          "b" b) "mL" lo) "mH" hi s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this)
        hk2v hk2 hj)).mpr hn
  exact ⟨hm, tab false _ rfl h.tabA, vent false _ rfl h.ventA, hm, tab true _ rfl h.tabB,
    vent true _ rfl h.ventB⟩

/-- The step's layout does not read the loop variable's name. -/
theorem stepReq_k2 (v : String → Nat) (high : Bool) (k2 : Nat) (h : StepReq (trip v high k2)) :
    StepReq (trip (withK2 v k2) high k2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

theorem tabsAt_k2 (v : String → Nat) (tanf tb : Nat → Nat) (k2 : Nat) (h : TabsAt v tanf tb k2) :
    TabsAt (withK2 v k2) tanf tb k2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- A half's parsed `requires`, rebuilt from numeric facts at any context reading the
half's values. -/
theorem halfReq_of (high : Bool) (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hW : 0 < v "W3b")
    (hreq : ∀ k2 < v "W3b", StepReq (trip v high k2))
    (htab : ∀ k2 < v "W3b", TabsAt v tanf tb k2) (hmod : v "modulus" ≤ 2 ^ v "ell") :
    SProp'.holds l3Defs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) c
      (if high then draftHB.requires else draftHA.requires) := by
  have body : SProp'.holds l3Defs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) c
      (.and (.cmp .lt (.lit 0) (.var "W3b"))
        (.and (.allLt "k2" (.var "W3b") (blockBody high (.var "cb")))
          (.allLt "k2" (.var "W3b") tripTables))) := by
    have vW := valN_var l3Defs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) c "W3b" (v "W3b") (hv "W3b")
    refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vW hW, ?_, ?_⟩
    · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
      intro k2 hk2
      have hvk := k2_values c v hv k2
      refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v)
        _ ?_ _).mp ?_
      · cases high
        · exact blockBody_calls
        · exact blockBodyB_calls
      · exact blockBody_of_stepReq _ _ (withK2 v k2) hvk high k2 (by simpa [withK2] using! hk2)
          (by simp [withK2]) (stepReq_k2 v high k2 (hreq k2 hk2))
    · rw [allLt_iff_de _ _ _ _ _ _ _ vW]
      intro k2 hk2
      have hvk := k2_values c v hv k2
      have hj : 2 ≤ v "W3a" - 1 - v "u2" := (hreq 0 (by omega)).j2
      refine (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v)
        _ tripTables_calls _).mp ?_
      have h := htab k2 hk2
      exact tripTables_of F _ (withK2 v k2) tanf tb hvk
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n) k2 (by simp [withK2])
        (by simpa [withK2] using! hk2) (by simpa [withK2] using! hj)
        (by simpa [withK2] using! hmod) (tabsAt_k2 v tanf tb k2 h)
  cases high
  · rw [ha_requires]; exact body
  · rw [hb_requires]; exact body

#verify_clean tripTE_value
#verify_clean tripTables_of
#verify_clean halfReq_of

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
