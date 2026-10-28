import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues
import FormalRV.Arithmetic.BitReverseVal
import FormalRV.QParamSpec.Basis.Readout.ReadoutEvent
import FormalRV.Shor.EkeraHastad.SourceEvent
import FormalRV.Shor.EkeraHastad.NonzeroSuccess

/-!
# Source-contract and event-window regression checks for Gidney2025

This module holds source-contract and event-window regression checks for Gidney2025; it does not prove the
final outcome chain. It keeps the actual source bindings (`callees_name_their_units`, `gQftMeasure_binders`,
`gQftMeasure_given_record`) and the regression that matters: the probability reader reaches the full extent
of the declared record bands (`first_record_base_below_window`, `probe_eventWidth`, `source_event_width`).
It also bounds the reference success mass (`ideal_success_mass_ge_sixth`, `ideal_success_mass_ge_eighth`)
and derives the analytic parameter bounds from the top precondition (`analytic_domain_of_requires`).

## The event and bit reversal

The event reads the two record words as recorded: no bit reversal is applied to them in `source_event_iff`
and `source_outcome_iff` (finding S14 of `docs/maintenance/SOUNDNESS_AUDIT_2026-10-10.md`).
`readout_reverse_eq` is a fact about `gQftMeasure`'s own `ensures`, which puts `wordRev(w, r)` on the data
wires: that decoder is the finite-width bit reversal. It is not part of the event.
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.OutcomesChain
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Audit.Gidney2025.ResourceProof (gDefs)
open FormalRV.Audit.TrivialFails (g25Pred g25Base2 g25_cBands_are_mx_and_my)

qparmspec_def gApproxModexpReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gApproxModexp"
qparmspec_def gGradientPrepReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gGradientPrep"
qparmspec_def gQftMeasureReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftMeasure"
qparmspec_def gMzDescendingReq from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "mzDescending"

theorem callees_name_their_units :
    gApproxModexpReq.unit = "gApproxModexp" ∧ gGradientPrepReq.unit = "gGradientPrep" ∧
      gQftMeasureReq.unit = "gQftMeasure" ∧ gMzDescendingReq.unit = "mzDescending" :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem callee_ensures_exist :
    (∃ e, gApproxModexpReq.ensures = some e) ∧ (∃ e, gGradientPrepReq.ensures = some e) ∧
      (∃ e, gMzDescendingReq.ensures = some e) ∧ (∃ e, gQftMeasureReq.ensures = some e) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem gQftMeasure_has_state_columns :
    (∃ a : Assertion, gQftMeasureReq.assumes = some a) ∧
      (∃ a : Assertion, gQftMeasureReq.ensures = some a) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The record word selects the coherent input; it is no longer independent of it. -/
theorem gQftMeasure_binders :
    gQftMeasureReq.binders = [("r", some (.pow (.lit 2) (.var "w"))), ("α", none)] := rfl

/-- The framed row is conditioned on its record (`given c[cb-top, cb+w-top) = r`) instead of
stating a deterministic outcome column. -/
theorem gQftMeasure_given_record : ∃ g, gQftMeasureReq.given = some g := ⟨_, rfl⟩

/-- The event reader reaches past the first nonempty record word's base.
This follows from its actual parsed bands, without assuming any circuit outcome. -/
theorem first_record_base_below_window (F : Nat) (c : Ctx) (cbn mxv : Nat)
    (hcb : SExpr.evalF gDefs (F + 2) c (.var "cb") = (cbn : ℂ))
    (hmx : SExpr.evalF gDefs (F + 2) c (.var "mx") = (mxv : ℂ))
    (hpos : 0 < mxv) : cbn < eventWidth gDefs (F + 2) c g25Pred := by
  have hend : toN (SExpr.evalF gDefs (F + 2) c (.add (.var "cb") (.var "mx"))) = cbn + mxv := by
    rw [evalF_add_any, hcb, hmx, ← Nat.cast_add, toN_natCast]
  have hmem : (SExpr.var "cb", .add (.var "cb") (.var "mx")) ∈ g25Pred.cBands := by
    rw [g25_cBands_are_mx_and_my]
    simp
  have hle := le_eventWidth_of_mem gDefs (F + 2) c g25Pred
    (.var "cb", .add (.var "cb") (.var "mx")) hmem
  rw [hend] at hle
  omega

noncomputable def probeCtx : Ctx :=
  { vars := [("cb", (8 : ℂ)), ("mx", (3 : ℂ)), ("my", (1 : ℂ)), ("gradBits", (2 : ℂ))] }

/-- The two parsed band extents are 11 and 14; the old reader incorrectly returned 3. -/
theorem probe_eventWidth (F : Nat) : eventWidth gDefs F probeCtx g25Pred = 14 := by
  have hb1 : toN (SExpr.evalF gDefs F probeCtx (.add (.var "cb") (.var "mx"))) = 11 := by
    simp [SExpr.evalF, Ctx.lookupVar, probeCtx, toN, toI] <;> decide
  have hb2 : toN (SExpr.evalF gDefs F probeCtx (g25Base2.add (.var "my"))) = 14 := by
    simp [SExpr.evalF, Ctx.lookupVar, probeCtx, g25Base2, toN, toI] <;> norm_num <;> decide
  show (g25Pred.cBands.map (fun b => toN (SExpr.evalF gDefs F probeCtx b.2))).foldl Nat.max 0 = 14
  rw [g25_cBands_are_mx_and_my]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hb1, hb2] <;> decide

#verify_clean callees_name_their_units
#verify_clean callee_ensures_exist
#verify_clean gQftMeasure_has_state_columns
#verify_clean gQftMeasure_binders
#verify_clean gQftMeasure_given_record
#verify_clean first_record_base_below_window
#verify_clean probe_eventWidth

open scoped BigOperators Classical
open FormalRV.Framework FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisReadoutEvent
open FormalRV.Shor.EkeraHastad.SourceEvent
open FormalRV.Shor.EkeraHastad.EkeraHastad (EHGoodPair)
open FormalRV.Audit.TrivialFails (g25Band1 g25Band2)

/-- The decoder of `gQftMeasure`'s `ensures` (the word `wordRev(w, r)` it leaves on the data
wires) is the existing finite-width bit reversal of the record word. -/
theorem readout_reverse_eq (Q : HoareQftMeasureState.Inst) :
    HoareQftMeasureValues.revN Q = bitReverseVal Q.w Q.r := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [HoareQftMeasureValues.revN_eq, HoareQftMeasureState.testBit_sum_ite]
  by_cases hj : j < Q.w
  · simp only [decide_eq_true hj, Bool.true_and, bitReverseVal_testBit _ _ _ hj]
  · rw [Nat.testBit_lt_two_pow ((bitReverseVal_lt Q.w Q.r).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega : Q.w ≤ j)))]
    simp [hj]

private theorem second_base_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs F c g25Base2 =
      ((v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) : Nat) : ℂ) := by
  apply evalF_add_nat
  · exact evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (valN_var _ _ _ _ _ (hv "mx"))
  · exact evalF_mul_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx")) (evalF_lit_any _ _ _ _) hx)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "gradBits"))
        (evalF_lit_any _ _ _ _) hg)

/-- Both words are read from their authored record bands, including the adder-record gap: record
`base + j` is bit `j` of the word. -/
theorem source_words_value (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    SExpr.evalF gDefs F c g25Band1 =
      (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx") : ℂ) ∧
    SExpr.evalF gDefs F c g25Band2 =
      (bitWord (fun j ↦ c.regs
        (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my") : ℂ) := by
  have base2 := second_base_value F c v hv hx hg
  exact ⟨evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _ (valN_var _ _ _ _ _ (hv "cb"))
      (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ (hv "mx"))),
    evalF_bandRead_eq_bitWord _ _ _ .c _ _ _ _ base2
      (evalF_add_nat _ _ _ _ _ _ _ base2 (valN_var _ _ _ _ _ (hv "my")))⟩

/-- The actual parsed event is the analytic good-pair test on the two record words as recorded,
with the first word nonzero. -/
theorem source_event_iff (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits") :
    SProp'.holds gDefs (F + 3) c g25Pred ↔
      EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
        (bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx"))
        (bitWord (fun j ↦ c.regs
          (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + j)) (v "my")) ∧
      bitWord (fun j ↦ c.regs (v "cb" + j)) (v "mx") ≠ 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have hmxy : v "my" ≤ v "mx" := by omega
  have words := source_words_value (F + 2) c v hv hx hg
  have words' := source_words_value (F + 3) c v hv hx hg
  exact holds_nonzeroGoodPairTest_iff gDefs (F + 2) c "u" "nMod" (by decide)
    (.sub (.var "mx") (.var "my")) (.var "my") (.var "ehLogD") g25Band1 g25Band2
    _ _ _ _ _ hm rfl
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx"))
      (valN_var _ _ _ _ _ (hv "my")) hmxy)
    (valN_var _ _ _ _ _ (hv "my")) (valN_var _ _ _ _ _ (hv "ehLogD")) words.1 words.2
    (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hv "mx"))
      (valN_var _ _ _ _ _ (hv "my")) hmxy) words'.1

/-- The analytic parameter bounds follow from the actual top precondition. -/
theorem analytic_domain_of_requires (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs F c ResourceProof.gTopReq.requires) :
    1 ≤ v "my" ∧ 2 ≤ v "mx" - v "my" ∧ 0 < v "ehLogD" ∧
      v "ehLogD" < 2 ^ (v "mx" - v "my") ∧ 2 ≤ v "gradBits" := by
  have hs : SProp'.holds gDefs F c
      (.and (.cmp .le (.lit 1) (.var "my"))
        (.and (.cmp .le (.lit 2) (.sub (.var "mx") (.var "my")))
          (.and (.cmp .lt (.lit 0) (.var "ehLogD"))
            (.and (.cmp .lt (.var "ehLogD")
              (.pow (.lit 2) (.sub (.var "mx") (.var "my"))))
              (.cmp .le (.lit 2) (.var "gradBits")))))) := by
    unfold ResourceProof.gTopReq at hr
    simp only [SProp'.holds] at hr ⊢
    tauto
  have hmxy : v "my" ≤ v "mx" := by
    have hm := hs.2.1
    simp only [SProp'.holds, CmpOp.rel, evalF_sub_any, evalF_var_any, evalF_lit_any,
      hv, toI, Complex.sub_re, Complex.natCast_re, Int.floor_natCast] at hm
    norm_num at hm
    omega
  have hsub := valN_sub gDefs F c _ _ _ _
    (valN_var _ _ _ _ _ (hv "mx")) (valN_var _ _ _ _ _ (hv "my")) hmxy
  have hp := valN_pow gDefs F c _ _ 2 _ (evalF_lit_any _ _ _ _) hsub
  simp only [SProp'.holds, CmpOp.rel, hp, hsub, evalF_var_any, evalF_lit_any,
    hv, toI_natCast] at hs
  exact_mod_cast hs

/-- The reference event has a `1/24` margin above the authored `1/8` bound. -/
theorem ideal_success_mass_ge_sixth (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs F c ResourceProof.gTopReq.requires) :
    (1 / 6 : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ v "mx"), ∑ k ∈ Finset.range (2 ^ v "my"),
      if EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD") j k ∧ j ≠ 0
      then FormalRV.Shor.EkeraHastad.EkeraEndToEnd.ehProb
        (v "my") (v "mx" - v "my") (v "ehLogD") j k else 0 := by
  obtain ⟨hy, hm, hd, hdb, _⟩ := analytic_domain_of_requires F c v hv hr
  have hw : v "my" + (v "mx" - v "my") = v "mx" := by omega
  simpa only [hw] using
    FormalRV.Shor.EkeraHastad.NonzeroSuccess.eh_nonzero_good_event_ge_sixth
      (v "my") (v "mx" - v "my") (v "ehLogD") hy hm hd hdb

/-- The analytic reference bound is reused unchanged; its distribution is not yet the program's. -/
theorem ideal_success_mass_ge_eighth (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hr : SProp'.holds gDefs F c ResourceProof.gTopReq.requires) :
    (1 / 8 : ℝ) ≤ ∑ j ∈ Finset.range (2 ^ v "mx"), ∑ k ∈ Finset.range (2 ^ v "my"),
      if EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD") j k ∧ j ≠ 0
      then FormalRV.Shor.EkeraHastad.EkeraEndToEnd.ehProb
        (v "my") (v "mx" - v "my") (v "ehLogD") j k else 0  := by
  exact (by norm_num : (1 / 8 : ℝ) ≤ 1 / 6).trans
    (ideal_success_mass_ge_sixth F c v hv hr)

/-- The probability reader covers exactly the two output words and their intervening records. -/
theorem source_event_width (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hx : 1 ≤ v "mx") (hg : 1 ≤ v "gradBits") :
    eventWidth gDefs F c g25Pred =
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by
  have h1 := valN_toN (evalF_add_nat gDefs F c _ _ _ _
    (valN_var _ _ _ _ _ (hv "cb")) (valN_var _ _ _ _ _ (hv "mx")))
  have h2 := valN_toN (evalF_add_nat gDefs F c _ _ _ _
    (second_base_value F c v hv hx hg) (valN_var _ _ _ _ _ (hv "my")))
  unfold eventWidth
  rw [g25_cBands_are_mx_and_my]
  simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h1, h2]
  have hle : v "cb" + v "mx" ≤
      v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1) + v "my" := by omega
  simp only [Nat.zero_max, max_eq_right hle, max_eq_left hle]

/-- The source outcome is a bound on the actual output density's selected physical diagonal: the
mass of the basis indices whose two record words, as recorded, pass the good-pair test with the
first word nonzero. No arithmetic implementation, reference distribution or success premise is
assumed. -/
theorem source_outcome_iff (F dim : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hm : 2 ≤ v "mx" - v "my") (hg : 1 ≤ v "gradBits")
    (hfit : c.recBase + v "cb" + v "mx" +
      (v "mx" - 1) * (v "gradBits" - 1) + v "my" ≤ dim) (ρ : DensityMat dim) :
    specOutcomes ResourceProof.gTopReq gDefs (F + 3) c dim ρ ↔
      (1 / 8 : ℝ) ≤ ∑ i : Fin (2 ^ dim),
        if EHGoodPair (v "mx" - v "my") (v "my") (v "ehLogD")
          (bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx"))
          (bitWord (fun j ↦ nat_to_funbool dim i.val
            (c.recBase + (v "cb" + v "mx" +
              (v "mx" - 1) * (v "gradBits" - 1) + j))) (v "my")) ∧
          bitWord (fun j ↦
            nat_to_funbool dim i.val (c.recBase + (v "cb" + j))) (v "mx") ≠ 0
        then (ρ i i).re else 0 := by
  have hx : 1 ≤ v "mx" := by omega
  have width := source_event_width (F + 3) c v hv hx hg
  have fit : c.recBase + eventWidth gDefs (F + 3) c g25Pred ≤ dim := by
    rw [width]
    omega
  unfold specOutcomes
  rw [FormalRV.Audit.TrivialFails.g25_outcomes_is_g25Pred]
  change _ ≤ (eventProb _ _ _ _ _ _).re ↔ _
  have hb := FormalRV.Audit.ShorSucceedsWithBoundedProbability.evalF_one_eighth
    gDefs (F + 3) c
  rw [hb, eventProb_re_eq_selected_sum gDefs (F + 3) c dim ρ g25Pred fit]
  simp only [Finset.sum_filter]
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  let bits := fun j ↦ nat_to_funbool dim i.val (c.recBase + j)
  let cc : Ctx := { c with regs := Nat.testBit (bitWord bits
    (eventWidth gDefs (F + 3) c g25Pred)) }
  have he := source_event_iff F cc v hv hm hg
  have hfirst := bitWord_subwindow bits (eventWidth gDefs (F + 3) c g25Pred)
    (v "cb") (v "mx") (by rw [width]; omega)
  have hsecond := bitWord_subwindow bits (eventWidth gDefs (F + 3) c g25Pred)
    (v "cb" + v "mx" + (v "mx" - 1) * (v "gradBits" - 1)) (v "my")
    (by rw [width])
  dsimp only [cc] at he
  rw [hfirst, hsecond] at he
  rw [he]
  dsimp only [bits]
  split_ifs <;> rfl

#verify_clean readout_reverse_eq
#verify_clean source_words_value
#verify_clean source_event_iff
#verify_clean analytic_domain_of_requires
#verify_clean ideal_success_mass_ge_sixth
#verify_clean ideal_success_mass_ge_eighth
#verify_clean source_event_width
#verify_clean source_outcome_iff
end FormalRV.Audit.Gidney2025.OutcomesChain
