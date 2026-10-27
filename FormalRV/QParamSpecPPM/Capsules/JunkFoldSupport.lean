import FormalRV.QParamSpecPPM.Capsules.QuarterFrameClosure
import FormalRV.QParamPPM.T.TResourceComposition

/-!
# Resource closure for parametric loops

This module proves resource closure for parametric loops by reusing the junk fold: `extend_frame`,
`frame_closed`, `preserves_clean`, `commutes` and `resource_local`.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.JunkFoldSupport

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamPPM.TResourceComposition

theorem extend_frame {dim : Nat} (data W0 : List Nat) (W : Nat → List Nat)
    (Jf : Nat → DensityMat dim → DensityMat dim) (xs : List Nat)
    (hframe : ∀ k ∈ xs, FrameClosedOn dim data (W k) (Jf k))
    (hnext : xs.Pairwise (fun i j => ∀ ρ, CleanOn dim (W j) ρ → CleanOn dim (W j) (Jf i ρ))) :
    ∀ J0, FrameClosedOn dim data W0 J0 →
      (∀ k ∈ xs, ∀ ρ, CleanOn dim W0 ρ → CleanOn dim (W k) (J0 ρ)) →
      FrameClosedOn dim data W0 (junkFoldL Jf xs J0) := by
  induction xs with
  | nil => intro _ h _; exact h
  | cons k xs ih =>
    intro J0 hJ hW
    have hnew := QuarterFrameClosure.frameClosed_comp hJ (hframe k (by simp))
      (fun _ h => h) (hW k (by simp))
    apply ih (fun j hj => hframe j (List.mem_cons_of_mem k hj))
      (List.pairwise_cons.mp hnext).2 (Jf k ∘ J0) hnew
    intro j hj ρ hρ
    exact (List.pairwise_cons.mp hnext).1 j hj _ (hW j (List.mem_cons_of_mem k hj) ρ hρ)

theorem frame_closed {dim : Nat} (data W0 : List Nat) (W : Nat → List Nat)
    (Jf : Nat → DensityMat dim → DensityMat dim) (xs : List Nat)
    (hframe : ∀ k ∈ xs, FrameClosedOn dim data (W k) (Jf k))
    (hnext : xs.Pairwise (fun i j => ∀ ρ, CleanOn dim (W j) ρ → CleanOn dim (W j) (Jf i ρ)))
    (hW : ∀ k ∈ xs, ∀ w ∈ W k, w ∈ W0) :
    FrameClosedOn dim data W0 (junkFoldL Jf xs id) :=
  extend_frame data W0 W Jf xs hframe hnext id (fun _ _ => rfl)
    (fun k hk _ hρ => cleanOn_mono (hW k hk) hρ)

theorem preserves_clean {dim : Nat} (W : List Nat)
    (Jf : Nat → DensityMat dim → DensityMat dim) (xs : List Nat)
    (hstep : ∀ k ∈ xs, ∀ ρ, CleanOn dim W ρ → CleanOn dim W (Jf k ρ)) :
    ∀ J0, (∀ ρ, CleanOn dim W ρ → CleanOn dim W (J0 ρ)) →
      ∀ ρ, CleanOn dim W ρ → CleanOn dim W (junkFoldL Jf xs J0 ρ) := by
  induction xs with
  | nil => intro _ h; exact h
  | cons k xs ih =>
    intro J0 hJ
    exact ih (fun j hj => hstep j (List.mem_cons_of_mem k hj)) (Jf k ∘ J0)
      (fun ρ hρ => hstep k (by simp) _ (hJ ρ hρ))

theorem commutes {dim : Nat} (Jf : Nat → DensityMat dim → DensityMat dim)
    (xs : List Nat) (C : BaseCom dim) (hstep : ∀ k ∈ xs, JunkCommutesWith (Jf k) C) :
    ∀ J0, JunkCommutesWith J0 C → JunkCommutesWith (junkFoldL Jf xs J0) C := by
  induction xs with
  | nil => intro _ h; exact h
  | cons k xs ih =>
    intro J0 hJ
    exact ih (fun j hj => hstep j (List.mem_cons_of_mem k hj)) (Jf k ∘ J0)
      (junkCommutesWith_comp hJ (hstep k (by simp)))

#verify_clean frame_closed
#verify_clean preserves_clean
#verify_clean commutes

theorem resource_local {dim : Nat} (U : Square dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (xs : List Nat)
    (hstep : ∀ k ∈ xs, ResourceLocal U (Jf k)) :
    ∀ J0, ResourceLocal U J0 → ResourceLocal U (junkFoldL Jf xs J0) := by
  induction xs with
  | nil => intro _ h; exact h
  | cons k xs ih =>
    intro J0 hJ
    exact ih (fun j hj => hstep j (List.mem_cons_of_mem k hj)) (Jf k ∘ J0)
      (resourceLocal_comp U J0 (Jf k) hJ (hstep k (by simp)))

#verify_clean resource_local

end FormalRV.QParamSpecPPM.JunkFoldSupport
