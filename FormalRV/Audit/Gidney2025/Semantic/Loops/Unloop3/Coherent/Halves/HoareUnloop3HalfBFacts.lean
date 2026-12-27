import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3ReqFacts
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Spec.HoareL3PairSpecB

/-!
# Coherent gUnloop3HalfB requires read trip by trip

This module reads the coherent `gUnloop3HalfB` `requires` trip by trip: the step's layout at the trip's values
and the trip's second table pair, collected in `TripFactsB` and read by `halfB_facts`. Only parsed `requires`
text is read.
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
open HoareUnloop3HalfCells (StepReq withK2 k2_values block_req blockBody)

theorem blockBodyB_calls :
    ∀ name ∈ SProp'.appsOf (blockBody true (.var "cb")), name ∈ tabNames := by
  simp [SProp'.appsOf, blockBody, SExpr.appsOf, HoareUnloop3HalfCells.jS,
    HoareUnloop3HalfCells.kS, HoareUnloop3HalfCells.cbK, HoareUnloop3HalfCells.slotS,
    HoareUnloop3HalfCells.slotBS, HoareUnloop3StepCells.widthE, HoareUnloop3StepCells.lkE,
    HoareUnloop3StepCells.ellE, HoareUnloop3StepCells.relE, HoareUnloop3HalfCells.pow2E]

theorem trip_tOff_true (v : String → Nat) (k2 : Nat) :
    HoareUnloop3HalfLowering.trip v true k2 "tOff" =
      v "tOff" + 2 * ((v "W3a" - 1 - v "u2") * (2 * v "W3b") + v "W3b" + v "W3b" - 1 - k2) *
        2 ^ (2 * v "w3") := rfl

/-- The facts HalfB's `requires` gives at each trip. -/
structure TripFactsB (v : String → Nat) (tanf tb : Nat → Nat) (k2 : Nat) : Prop where
  req : StepReq (HoareUnloop3HalfLowering.trip v true k2)
  mod_le : v "modulus" ≤ 2 ^ v "ell"
  tabB : TabNum v tanf (HoareUnloop3HalfLowering.trip v true k2 "tOff")
  ventB : VentNum v tanf tb (HoareUnloop3HalfLowering.trip v true k2 "tOff")

/-- The coherent HalfB `requires`, read at every trip. -/
theorem halfB_facts (F : Nat) (c : Ctx) (v : String → Nat) (tanf tb : Nat → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ))
    (hr : SProp'.holds l3Defs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) c draftHB.requires) :
    0 < v "W3b" ∧ ∀ k2 < v "W3b", TripFactsB v tanf tb k2 := by
  rw [hb_requires] at hr
  obtain ⟨h0, hblk, htab⟩ := hr
  have vW := valN_var l3Defs (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) c "W3b" (v "W3b") (hv "W3b")
  have hW : 0 < v "W3b" := lt_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) vW h0
  refine ⟨hW, fun k2 hk2 ↦ ?_⟩
  rw [allLt_iff_de _ _ _ _ _ _ _ vW] at hblk htab
  have hvk := k2_values c v hv k2
  have hblk' := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v)
    _ blockBodyB_calls _).mpr (hblk k2 hk2)
  have htab' := (holds_defEnv_congr gDefs l3Defs tabNames tab_agree tab_closed (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v)
    _ tripTables_calls _).mpr (htab k2 hk2)
  have hreq := block_req (FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v) (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) hvk true
    (.var "cb") (v "cb") (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "cb")) k2
    (by simpa [withK2] using! hk2) (by simp [withK2]) v rfl
    (fun s h1 h2 ↦ by simp [withK2]) hblk'
  have hj := hreq.j2
  have hjv : 2 ≤ v "W3a" - 1 - v "u2" := hj
  obtain ⟨-, -, -, hm, htB, hvB⟩ := htab'
  have hmod : v "modulus" ≤ 2 ^ v "ell" :=
    le_of_holds _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "modulus"))
      (valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [withK2] using! hvk "ell"))) hm
  have hte (cc : Ctx) (hcc : ∀ s, s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"] →
      cc.lookupVar s = (withK2 v k2 s : ℂ)) (f : Nat) :
      SExpr.evalF gDefs f cc tripTEB =
        (HoareUnloop3HalfLowering.trip v true k2 "tOff" : ℂ) := by
    have e (s : String) (hs : s ∈ ["tOff", "W3a", "u2", "W3b", "k2", "w3"]) :=
      valN_var gDefs f cc s _ (hcc s hs)
    rw [trip_tOff_true]
    have hk : k2 < v "W3b" := hk2
    unfold tripTEB
    refine evalF_add_nat _ _ _ _ _ _ _ (by simpa [withK2] using! e "tOff" (by simp)) ?_
    refine evalF_mul_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) ?_) ?_
    · refine valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ ?_ (evalF_lit_any _ _ _ 1) ?_)
        (by simpa [withK2] using! e "k2" (by simp)) ?_
      · exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _
            (by simpa [withK2] using! e "W3a" (by simp)) (evalF_lit_any _ _ _ _) (by omega))
            (by simpa [withK2] using! e "u2" (by simp)) (by omega))
          (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2)
            (by simpa [withK2] using! e "W3b" (by simp))))
          (by simpa [withK2] using! e "W3b" (by simp)))
          (by simpa [withK2] using! e "W3b" (by simp))
      · omega
      · omega
    · exact pow2E_value gDefs f cc (v "w3") (by simpa [withK2] using! e "w3" (by simp))
  refine ⟨hreq, hmod, ?_, ?_⟩
  · have hi := (tabAddr_iff F (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) tanf hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n) (by simpa [withK2] using! hmod)
      tripTEB _
      (fun f a ↦ hte _ (fun s hs ↦ by
        have := bind_values _ _ hvk "addr" a s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this) f)).mp
      (by
        have hf : FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v = FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F (withK2 v k2) := rfl
        rw [← hf]; exact htB)
    intro addr ha
    simpa [withK2] using! hi addr (by simpa [withK2] using! ha)
  · have hf : FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel F v = (F + AnfFold.anfFuel (2 * v "w3") (v "ell" + 1)
        (2 ^ (2 * v "w3")) + 2) + 1 := by unfold FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel; omega
    rw [hf] at hvB
    have hi := (ventLaw_iff _ (c.withVar "k2" (k2 : ℂ)) (withK2 v k2) tanf tb hvk
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
      (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n) tripTEB _
      (fun f k b lo hi ↦ hte _ (fun s hs ↦ by
        have := bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values _ _ hvk "cube" k)
          "b" b) "mL" lo) "mH" hi s
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simpa [Symbolic.Env.update] using! this) f)).mp
      hvB
    intro k hk b hb' lo hlo hi' hhi
    simpa [withK2, HoareUnloop3StepCells.VentLaw] using! hi k hk b (by simpa [withK2] using! hb') lo
      (by simpa [withK2] using! hlo) hi' (by simpa [withK2] using! hhi)

#verify_clean blockBodyB_calls
#verify_clean halfB_facts

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
