import FormalRV.QParamSpecPPM.Capsules.ConditionalFrameClosure
import FormalRV.QParamPPM.Quarter.GenericQuarterProduction

/-!
# Applied-frame closure of the complete T resource channel

The positive injection has its prefix junk followed by conditional quarter junk. The negative
injection then has one more quarter junk map. The next reset record stays clean because the
earlier maps act on different resource wires; no whole-injection frame equality is assumed.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.TFrameClosure

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.ConditionalCapsule FormalRV.QParamSpecPPM.QuarterFrameClosure

noncomputable def positiveJ (dim A ar a0 a1 B br b0 b1 : Nat) :
    DensityMat dim → DensityMat dim :=
  conditionalJ a0 (qrJunk dim B br b0 b1) ∘ qrJunk dim A ar a0 a1

noncomputable def negativeJ (dim A ar a0 a1 B br b0 b1 C cr c0 c1 : Nat) :
    DensityMat dim → DensityMat dim :=
  qrJunk dim C cr c0 c1 ∘ positiveJ dim A ar a0 a1 B br b0 b1

/-- An untouched future reset record remains zero after the concrete quarter/T prefix junk. -/
theorem keeps_reset {dim A ar a0 a1 w : Nat} (h0 : a0 < dim) (hw : w < dim)
    (hfresh : w ∉ [A, ar, a0, a1]) :
    ∀ ρ, CleanOn dim [w] ρ → CleanOn dim [w] (qrJunk dim A ar a0 a1 ρ) := by
  apply qrJunk_keeps_clean h0
  intro x hx
  have hxw := List.mem_singleton.mp hx
  subst x
  have hs : w ≠ A ∧ w ≠ ar ∧ w ≠ a0 ∧ w ≠ a1 := by
    simpa only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, not_false_eq_true,
      and_true] using hfresh
  exact ⟨hw, hs⟩

/-- The conditional correction cannot disturb a later reset slot, on either branch. -/
theorem positive_preserves_reset {dim A ar a0 a1 B br b0 b1 w : Nat}
    (ha0 : a0 < dim) (hb0 : b0 < dim) (hw : w < dim)
    (hA : w ∉ [A, ar, a0, a1]) (hB : w ∉ [B, br, b0, b1]) :
    ∀ ρ, CleanOn dim [w] ρ → CleanOn dim [w] (positiveJ dim A ar a0 a1 B br b0 b1 ρ) := by
  have hguard : a0 ∉ [w] := by
    simp only [List.mem_singleton]
    intro he
    exact hA (by simp [← he])
  intro ρ hρ
  exact ConditionalFrameClosure.preserves_clean (keeps_reset hb0 hw hB) hguard
    (keeps_reset ha0 hw hA ρ hρ)

/-- The actual positive T junk preserves the complete retained-data marginal. -/
theorem positive_frameClosed (dim A M ar a0 a1 B br b0 b1 : Nat)
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (data clean : List Nat)
    (hdataA : ∀ w ∈ [A, ar, a0, a1], w ∉ data)
    (hdataB : ∀ w ∈ [B, br, b0, b1], w ∉ data)
    (hresetB : br ∉ [A, ar, a0, a1]) (hcleanA : ar ∈ clean) (hcleanB : br ∈ clean) :
    FrameClosedOn dim data clean (positiveJ dim A ar a0 a1 B br b0 b1) := by
  have hA := quarter_frameClosed dim A ar a0 a1 ha.a_lt ha.rr_lt ha.r0_lt ha.r1_lt
    ha.arr (Ne.symm ha.ar1) data [ar] hdataA (by simp)
  have hB := quarter_frameClosed dim B br b0 b1 hb.a_lt hb.rr_lt hb.r0_lt hb.r1_lt
    hb.arr (Ne.symm hb.ar1) data [br] hdataB (by simp)
  have hguard : a0 ∉ [br] := by
    simp only [List.mem_singleton]
    intro he
    exact hresetB (by simp [← he])
  have hconditional := ConditionalFrameClosure.frameClosed hB ha.r0_lt
    (hdataA a0 (by simp)) hguard
  apply frameClosed_comp hA hconditional
  · intro ρ hρ w hw
    have hw' := List.mem_singleton.mp hw
    subst w
    exact hρ ar hcleanA
  · intro ρ hρ
    apply keeps_reset ha.r0_lt hb.rr_lt hresetB ρ
    intro w hw
    have hw' := List.mem_singleton.mp hw
    subst w
    exact hρ br hcleanB

/-- The negative T junk additionally applies the final quarter resource map, whose reset slot
is proved fresh after both earlier stages. All separation premises concern concrete wires. -/
theorem negative_frameClosed (dim A M ar a0 a1 B br b0 b1 C cr c0 c1 : Nat)
    (ha : Resources dim A M ar a0 a1) (hb : Resources dim B M br b0 b1)
    (hc : Resources dim C M cr c0 c1) (data clean : List Nat)
    (hdataA : ∀ w ∈ [A, ar, a0, a1], w ∉ data)
    (hdataB : ∀ w ∈ [B, br, b0, b1], w ∉ data)
    (hdataC : ∀ w ∈ [C, cr, c0, c1], w ∉ data)
    (hresetB : br ∉ [A, ar, a0, a1])
    (hresetCA : cr ∉ [A, ar, a0, a1]) (hresetCB : cr ∉ [B, br, b0, b1])
    (hcleanA : ar ∈ clean) (hcleanB : br ∈ clean) (hcleanC : cr ∈ clean) :
    FrameClosedOn dim data clean (negativeJ dim A ar a0 a1 B br b0 b1 C cr c0 c1) := by
  have hpositive := positive_frameClosed dim A M ar a0 a1 B br b0 b1 ha hb data clean
    hdataA hdataB hresetB hcleanA hcleanB
  have hC := quarter_frameClosed dim C cr c0 c1 hc.a_lt hc.rr_lt hc.r0_lt hc.r1_lt
    hc.arr (Ne.symm hc.ar1) data [cr] hdataC (by simp)
  apply frameClosed_comp hpositive hC (fun _ hρ ↦ hρ)
  intro ρ hρ
  apply positive_preserves_reset ha.r0_lt hb.r0_lt hc.rr_lt hresetCA hresetCB ρ
  intro w hw
  have hw' := List.mem_singleton.mp hw
  subst w
  exact hρ cr hcleanC

#verify_clean FormalRV.QParamSpecPPM.TFrameClosure.keeps_reset
#verify_clean FormalRV.QParamSpecPPM.TFrameClosure.positive_preserves_reset
#verify_clean FormalRV.QParamSpecPPM.TFrameClosure.positive_frameClosed
#verify_clean FormalRV.QParamSpecPPM.TFrameClosure.negative_frameClosed

end FormalRV.QParamSpecPPM.TFrameClosure
