import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotationSupport

/-!
# Frame closure of a primitive rotation's junk

This module proves that the junk of a primitive rotation of depth at most 3 keeps clean any wires it
does not touch (`junk_preserves_clean`) and that the rotation is frame-closed on any data wires
outside its touched set (`frame_closed`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRotation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation

theorem junk_preserves_clean (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3)
    (hr : ResourcesReady cfg st env aenv site dim r) (V : List Nat)
    (hv : ∀ w ∈ V, w < dim)
    (hfresh : ∀ w ∈ V, w ∉ touched cfg st env aenv site r)
    (ρ : DensityMat dim) (hV : CleanOn dim V ρ) :
    CleanOn dim V (junk cfg st env aenv site dim r ρ) := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simpa only [junk, hz, id_eq] using hV
  · simpa only [junk, hz, id_eq] using hV
  · simp only [ResourcesReady, hz] at hr
    simp only [touched, hz] at hfresh
    simp only [junk, hz]
    apply QuarterRotEncapsulation.qrJunk_keeps_clean hr.1.r0_lt _ _ hV
    intro w hw
    exact ⟨hv w hw, by simpa only [List.mem_cons, List.mem_singleton, not_or,
      List.not_mem_nil, not_false_eq_true, and_true] using hfresh w hw⟩
  · cases hn : r.neg with
    | false =>
      simp only [ResourcesReady, hz, hn, Bool.false_eq_true, ite_false] at hr
      simp only [touched, hz, hn, Bool.false_eq_true, ite_false] at hfresh
      simp only [junk, hz, hn, Bool.false_eq_true, ite_false]
      apply TResourceComposition.positive_preserves_clean hr.1.r0_lt hr.2.1.r0_lt hv _ _ hV
      all_goals
        intro w hw
        exact fun hm ↦ hfresh w hw
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)
    | true =>
      simp only [ResourcesReady, hz, hn, ite_true] at hr
      simp only [touched, hz, hn, ite_true] at hfresh
      simp only [junk, hz, hn, ite_true]
      apply TResourceComposition.negative_preserves_clean hr.1.r0_lt hr.2.1.r0_lt
        hr.2.2.2.1.r0_lt hv _ _ _ hV
      all_goals
        intro w hw
        exact fun hm ↦ hfresh w hw
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; tauto)

theorem frame_closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (site : GExpr) (dim : Nat) (r : RotSym) (he : depth r ≤ 3)
    (hr : ResourcesReady cfg st env aenv site dim r) (data : List Nat)
    (hout : ∀ w ∈ touched cfg st env aenv site r, w ∉ data) :
    FrameClosedOn dim data (clean cfg st env aenv r) (junk cfg st env aenv site dim r) := by
  have hz : depth r = 0 ∨ depth r = 1 ∨ depth r = 2 ∨ depth r = 3 := by omega
  rcases hz with hz | hz | hz | hz
  · simp only [junk, hz]; exact fun _ _ ↦ rfl
  · simp only [junk, hz]; exact fun _ _ ↦ rfl
  · simp only [ResourcesReady, hz] at hr
    simp only [touched, hz] at hout
    simp only [junk, clean, hz]
    exact QuarterFrameClosure.quarter_frameClosed dim _ _ _ _ hr.1.a_lt hr.1.rr_lt
      hr.1.r0_lt hr.1.r1_lt hr.1.arr (Ne.symm hr.1.ar1) data _ hout (by simp)
  · cases hn : r.neg with
    | false =>
      simp only [ResourcesReady, hz, hn, Bool.false_eq_true, ite_false] at hr
      simp only [touched, hz, hn, Bool.false_eq_true, ite_false] at hout
      simp only [junk, clean, hz, hn, Bool.false_eq_true, ite_false]
      apply TFrameClosure.positive_frameClosed dim _ (cfg.measAnc.eval env aenv) _ _ _ _ _ _ _
        hr.1 hr.2.1 data _
      · intro w hw; exact hout w
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      · intro w hw; exact hout w
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      · exact fun hm ↦ hr.2.2.1 (by simp) hm
      · simp
      · simp
    | true =>
      simp only [ResourcesReady, hz, hn, ite_true] at hr
      simp only [touched, hz, hn, ite_true] at hout
      simp only [junk, clean, hz, hn, ite_true]
      apply TFrameClosure.negative_frameClosed dim _ (cfg.measAnc.eval env aenv) _ _ _ _ _ _
        _ _ _ _ _ hr.1 hr.2.1 hr.2.2.2.1 data _
      · intro w hw; exact hout w
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      · intro w hw; exact hout w
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      · intro w hw; exact hout w
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; tauto)
      · exact fun hm ↦ hr.2.2.1 (by simp) hm
      · exact fun hm ↦ hr.2.2.2.2.2.1 (by simp) hm
      · exact fun hm ↦ hr.2.2.2.2.2.2 (by simp) hm
      · simp
      · simp
      · simp

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.junk_preserves_clean
#verify_clean FormalRV.QParamSpecPPM.PrimitiveRotation.frame_closed

end FormalRV.QParamSpecPPM.PrimitiveRotation
