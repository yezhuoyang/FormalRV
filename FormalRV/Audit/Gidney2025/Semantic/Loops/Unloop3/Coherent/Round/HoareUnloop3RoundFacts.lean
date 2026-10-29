import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Round.HoareUnloop3RoundLabels

/-!
# Round geometry from its parsed requires

This module reads the round's geometry from its parsed `requires`: the two new conjuncts (the forward records'
base above `top`, the exponent register below the residue; `rd_extra`), the halves' layouts at their call
values (`hlay_of_round`, `hlayB_of_round`), the round's geometry (`rdGeo_of`), and the vent's record band
(`rlink_of`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3StepCells (bandWidth)
open HoareUnloop3HalfLowering (trip)
open HoareUnloop3HalfCells (StepReq)
open HoareUnloop3RoundLowering (ventBase halfBValues)
open HoareUnloop3RoundCells (Geometry)

def topE : SExpr :=
  (((SExpr.var "top").add ((SExpr.var "u2").mul bw2E)).add cwfE).add l4wE

def dlogRegE : SExpr :=
  (SExpr.var "dlogBase").add ((SExpr.lit 3).mul ((SExpr.var "W3a").mul (.var "w3")))

/-- The round's two new geometry conjuncts. -/
theorem rd_extra (F : Nat) (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (hr : SProp'.holds l3Defs F c draftRound.requires) :
    w "top" + w "u2" * (2 * w "W3b" * bandWidth w) + CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb" ∧
      w "dlogBase" + 3 * (w "W3a" * w "w3") ≤ w "resBase" := by
  have geo := round_old F c w hv hr
  have hj := (geo.reqA 0 geo.pos).j2
  simp only [HoareUnloop3HalfLowering.trip_j] at hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, etop, edl⟩ := hr
  have vv (s : String) := valN_var l3Defs F c s (w s) (hv s)
  change SProp'.holds l3Defs F c (.cmp .le topE (.var "cb")) at etop
  change SProp'.holds l3Defs F c (.cmp .le dlogRegE (.var "resBase")) at edl
  refine ⟨le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
    (evalF_add_nat _ _ _ _ _ _ _ (vv "top") (evalF_mul_nat _ _ _ _ _ _ _ (vv "u2")
      (bw2E_value F c w hv))) (cwfE_value F c w hv (by omega))) (l4wE_value F c w hv))
    (vv "cb") etop, le_of_holds _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (vv "dlogBase")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 3) (evalF_mul_nat _ _ _ _ _ _ _ (vv "W3a") (vv "w3"))))
    (vv "resBase") edl⟩

/-- HalfB's step layouts at its call values. -/
theorem stepReq_vb (w : String → Nat) (ms k2 : Nat)
    (h : StepReq (trip (halfBValues w) true k2)) : StepReq (trip (vbOf w ms) true k2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩

theorem tabsAt_vb (w : String → Nat) (ms : Nat) (tanf tb : Nat → Nat) (k2 : Nat)
    (h : TabsAt w tanf tb k2) : TabsAt (vbOf w ms) tanf tb k2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem hlay_of_round {T : Tables} (w : String → Nat) (tanf tb : Nat → Nat) (geo : Geometry w)
    (hN : RoundNum T w tanf tb) : HLay w :=
  hlay_of_facts w tanf tb geo.pos (fun k2 hk2 ↦
    ⟨geo.reqA k2 hk2, hN.mod_le, (hN.tabs k2 hk2).tabA, (hN.tabs k2 hk2).ventA⟩)

theorem hlayB_of_round {T : Tables} (w : String → Nat) (ms : Nat) (tanf tb : Nat → Nat) (geo : Geometry w)
    (hN : RoundNum T w tanf tb) : HLayB (vbOf w ms) :=
  hlayB_of_facts (vbOf w ms) tanf tb geo.pos (fun k2 hk2 ↦
    ⟨stepReq_vb w ms k2 (geo.reqB k2 hk2), hN.mod_le,
      (tabsAt_vb w ms tanf tb k2 (hN.tabs k2 hk2)).tabB,
      (tabsAt_vb w ms tanf tb k2 (hN.tabs k2 hk2)).ventB⟩)

/-- The round's geometry. -/
theorem rdGeo_of {T : Tables} (F : Nat) (c : Ctx) (w : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ)) (hr : SProp'.holds l3Defs F c draftRound.requires)
    (hN : RoundNum T w tanf tb) : RdGeo w := by
  have geo := round_old F c w hv hr
  obtain ⟨ht, hd⟩ := rd_extra F c w hv hr
  exact ⟨hlay_of_round w tanf tb geo hN, geo.res_help, ht, geo.band_rec, hd⟩

/-- The vent's record band sits between `top` and `cb`. -/
theorem rlink_of (w : String → Nat) (g : RdGeo w) : RLink w := by
  have hh := g.hl.all
  have htop := g.top_ok
  have hmul : uR w * owN w ≤ (w "W3a" - 3) * owN w :=
    Nat.mul_le_mul_right _ (by unfold uR; omega)
  have hsplit : (w "W3a" - 2) * owN w = (w "W3a" - 3) * owN w + owN w := by
    rw [show w "W3a" - 2 = (w "W3a" - 3) + 1 by omega, Nat.add_mul, one_mul]
  have hlk : 2 * w "w3" + 1 ≤ 2 ^ (2 * w "w3") := Nat.lt_two_pow_self
  refine ⟨?_, ?_, g.res_help2⟩ <;>
  · simp only [ventBase, uR, CWFN, HoareUnloop3RecordSource.fourthWidth, lkN, owN, swN] at *
    omega

#verify_clean rd_extra
#verify_clean hlayB_of_round
#verify_clean rdGeo_of
#verify_clean rlink_of

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
