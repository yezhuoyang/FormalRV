import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRunCertificate
import FormalRV.QParamSpecPPM.PrimitiveRuns.PrimitiveRotationFrame

/-!
# Frame closure of a primitive rotation run

This module proves that frame closure extends along a list of steps whose junk keeps the later
steps' clean pools clean (`extend`), and from it that the junk of a ready primitive rotation run is
frame-closed on its data wires (`frame_closed`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.PrimitiveRunFrame

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.CheckedCompilation FormalRV.QParamSpecPPM.ExactRunComposition
open FormalRV.QParamSpecPPM.PrimitiveRunAllocation FormalRV.QParamSpecPPM.PrimitiveRunCertificate

theorem extend (dim : Nat) (data W : List Nat) (ss : List (Step dim))
    (hl : ∀ s ∈ ss, FrameClosedOn dim data s.clean s.junk)
    (hp : ss.Pairwise (fun a b ↦ ∀ ρ, CleanOn dim b.clean ρ → CleanOn dim b.clean (a.junk ρ))) :
    ∀ J, FrameClosedOn dim data W J →
      (∀ s ∈ ss, ∀ ρ, CleanOn dim W ρ → CleanOn dim s.clean (J ρ)) →
      FrameClosedOn dim data W (junkFrom ss J) := by
  induction ss with
  | nil => intro J hJ _; exact hJ
  | cons a ss ih =>
    intro J hJ hw
    have hnew := QuarterFrameClosure.frameClosed_comp hJ (hl a (by simp))
      (fun _ h ↦ h) (hw a (by simp))
    apply ih (fun s hs ↦ hl s (by simp [hs])) (List.pairwise_cons.mp hp).2 (a.junk ∘ J) hnew
    intro s hs ρ hρ
    exact (List.pairwise_cons.mp hp).1 s hs _ (hw s (by simp [hs]) ρ hρ)

theorem frame_closed (cfg : Placement) (st : Cursor) (env : VarEnv) (aenv : ArrEnv)
    (dim : Nat) (base : GExpr) (rs : List RotSym) (data : List Nat)
    (h : Ready cfg st env aenv dim base rs data) :
    FrameClosedOn dim data
      (cleanPool (stages cfg env aenv dim (items cfg base 0 st rs)))
      (junkFrom (stages cfg env aenv dim (items cfg base 0 st rs)) id) := by
  apply extend
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact PrimitiveRotation.frame_closed cfg i.before env aenv i.site dim i.rotation
      (h.primitive i.rotation (rotation_mem cfg st base rs i hi)).2 (h.resources i hi)
      data (h.touchedOutside i hi)
  · apply pairwise_map_of_mem _ _ _ _ _ h.separated
    intro a ha b hb hab ρ hρ
    exact PrimitiveRotation.junk_preserves_clean cfg a.before env aenv a.site dim a.rotation
      (h.primitive a.rotation (rotation_mem cfg st base rs a ha)).2 (h.resources a ha)
      _ (h.cleanBounded b hb) hab ρ hρ
  · exact fun _ _ ↦ rfl
  · intro s hs ρ hρ
    apply cleanOn_mono ?_ hρ
    exact fun w hw ↦ List.mem_flatMap.mpr ⟨s, hs, hw⟩

#verify_clean FormalRV.QParamSpecPPM.PrimitiveRunFrame.frame_closed

end FormalRV.QParamSpecPPM.PrimitiveRunFrame
