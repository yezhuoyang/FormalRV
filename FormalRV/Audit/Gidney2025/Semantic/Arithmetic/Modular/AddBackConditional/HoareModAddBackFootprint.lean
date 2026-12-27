import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Modular.AddBackConditional.HoareModAddBackEnvelope

/-!
# Add-back source family's footprint

This module shows that the proposed add-back source family's input names every physical wire (`wireList`,
`writer_wires`, `family_mem`, `input_rest`) and that its output forgets exactly the conditional adder's
scratch records, retaining the deferred flag record and spectators (`output_rest`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareModAddBackFootprint

open FormalRV.Framework
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareModAddBackPlacement (Layout)
open HoareModAddBackWriter (writer core spectator rail railEnd flagAt scratchEnd recAt)
open HoareModAddBackEnvelope (family target context values context_values)
open ModAddBackRow (flagW)
open ResourceProof (gDefs)

def wireList (post : Bool) (v : String → Nat) : List Nat :=
  let ss := if post then strideWires 0 1 (v "cb") ++
    strideWires (v "cb" + v "bits") 1 (v "dim" - (v "cb" + v "bits"))
    else strideWires 0 1 (v "dim")
  let data := (((ss ++ strideWires (v "base") 3 (v "bits" + 1)) ++
    strideWires (v "base" + 1) 3 (v "bits" + 1)) ++
    strideWires (v "base" + 2) 3 (v "bits" + 1)) ++ [v "base" + flagW (v "bits")]
  if post then data ++ [v "cb" + v "rOff"]
  else (data ++ strideWires (v "cb") 1 (v "bits")) ++ [v "cb" + v "rOff"]

theorem writer_wires (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) :
    Writer.wires gDefs F c (writer post) = wireList post v := by
  have va (n : String) := valN_var gDefs F c n (v n) (hv n)
  have ve : SExpr.evalF gDefs F c railEnd =
      ((v "base" + 3 * (v "bits" + 1) : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "base")
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _)
        (HoareModAddSub.width_value F (v "bits") c (hv "bits")))
  have vf : SExpr.evalF gDefs F c flagAt =
      ((v "base" + flagW (v "bits") : Nat) : ℂ) := by
    simpa only [flagW, Nat.add_assoc] using!
      evalF_add_nat gDefs F c railEnd (.lit 2) _ 2 ve (evalF_lit_any _ _ _ _)
  have vs : SExpr.evalF gDefs F c scratchEnd = ((v "cb" + v "bits" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "cb") (va "bits")
  have vr : SExpr.evalF gDefs F c recAt = ((v "cb" + v "rOff" : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (va "cb") (va "rOff")
  have hfl := wires_one_q gDefs F c flagAt _ vf
  have hrec := wires_one_q gDefs F c recAt _ vr
  have hsc := wires_range_q gDefs F c (.var "cb") scratchEnd _ _ (va "cb") vs
  have hz0 := wires_range_q gDefs F c (.lit 0) (.var "dim") _ _
    (evalF_lit_any _ _ _ _) (va "dim")
  have hzl := wires_range_q gDefs F c (.lit 0) (.var "cb") _ _
    (evalF_lit_any _ _ _ _) (va "cb")
  have hzh := wires_range_q gDefs F c scratchEnd (.var "dim") _ _ vs (va "dim")
  cases post <;>
    simp only [writer, core, spectator, wireList, Bool.false_eq_true, ite_false, ite_true,
      Writer.wires, hfl, hrec, hsc, hz0, hzl, hzh, HoareModAddBackWriter.rail_wires _ _ _ hv,
      Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel_left]

theorem mem_wireList (post : Bool) (v : String → Nat)
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff")) (q : Nat) :
    q ∈ wireList post v ↔ q < v "dim" ∧
      (post = true → ¬ (v "cb" ≤ q ∧ q < v "cb" + v "bits")) := by
  have hd := h.records_after
  have hp := h.persistent_after
  have hr := h.records_fit
  cases post <;>
    simp only [wireList, Bool.false_eq_true, ite_false, ite_true, List.mem_append,
      List.mem_singleton, FormalRV.QParamSpec.BasisRail.mem_stride1,
      mem_stride3, flagW, true_implies, false_implies, and_true] <;> omega

theorem family_mem (post : Bool) (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ)) (q : Nat) :
    q ∈ Ket.wires gDefs F c (family post) ↔ q ∈ wireList post v := by
  have hdim := valN_pow gDefs F c (.lit 2) (.var "dim") 2 (v "dim")
    (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "dim"))
  have hb (z : Nat) : SExpr.evalF gDefs F (c.withVar "z" (z : ℂ))
      (.pow (.lit 2) HoareModAddBackWriter.widthE) = (2 ^ (v "bits" + 1) : Nat) :=
    valN_pow _ _ _ _ _ 2 (v "bits" + 1) (evalF_lit_any _ _ _ _)
      (HoareModAddSub.width_value F _ _ (by
        simpa [Ctx.withVar, Ctx.lookupVar] using! hv "bits"))
  have hw (z b : Nat) : Writer.wires gDefs F (context c (z, b)) (writer post) =
      wireList post v := by
    rw [writer_wires post F _ _ (context_values c v (z, b) hv)]
    rfl
  have hk (z b : Nat) : Ket.wires gDefs F (context c (z, b))
      (if post then .smul HoareModAddBackEnvelope.phase (.w (writer true))
        else .w (writer false)) = wireList post v := by
    cases post <;> simpa only [Ket.wires, Bool.false_eq_true, ite_false, ite_true] using! hw z b
  simp only [family, Ket.wires, List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, b, hb', hq⟩
    simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton] at ha
    obtain ⟨z, _, rfl⟩ := ha
    simp only [valN_toN (hb z), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton] at hb'
    obtain ⟨b, _, rfl⟩ := hb'
    have hh := hk z b
    simp only [context] at hh
    rwa [hh] at hq
  · intro hq
    refine ⟨0, ?_, 0, ?_, ?_⟩
    · simp only [valN_toN hdim, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hh := hb 0
      simp only [Nat.cast_zero] at hh
      simp only [valN_toN hh, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
        List.mem_range, List.mem_singleton]
      exact ⟨0, Nat.two_pow_pos _, by simp⟩
    · have hh := hk 0 0
      simp only [context, Nat.cast_zero] at hh
      rwa [hh]

theorem input_rest (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff")) :
    restWires (v "dim") (Ket.wires gDefs F c (family false)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  have hh := FormalRV.QParamSpec.BasisForget.mem_restWires _ _ q hq
  apply hh.2
  rw [family_mem false F c v hv, mem_wireList false v h]
  exact ⟨hh.1, by simp⟩

theorem output_rest (F : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ n, c.lookupVar n = (v n : ℂ))
    (h : Layout (v "dim") (v "base") (v "bits") (v "cb") (v "rOff")) (q : Nat) :
    q ∈ restWires (v "dim") (Ket.wires gDefs F c target) ↔
      v "cb" ≤ q ∧ q < v "cb" + v "bits" := by
  have hp := h.persistent_after
  have hr := h.records_fit
  simp only [restWires, List.mem_filter, List.mem_range, decide_eq_true_eq,
    target, Ket.wires, family_mem true F c v hv, mem_wireList true v h, true_implies]
  omega

#verify_clean writer_wires
#verify_clean mem_wireList
#verify_clean family_mem
#verify_clean input_rest
#verify_clean output_rest

end FormalRV.Audit.Gidney2025.HoareModAddBackFootprint
