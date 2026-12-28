import FormalRV.QParamSpecPPM.Capsules.HCompilerCertificate
import FormalRV.QParamSpecPPM.Capsules.ResourceCommutation

/-!
# The H cell in contiguous VM regions

This module places the H cell in contiguous VM regions with explicit resource closure. It defines the
`clean` and `privateWires` lists, the `command`, `leafJunk` and `junk`, and proves `lowering`,
`leaf_preserves`, `junk_preserves`, `command_preserves`, `frame_closed` and `junk_commutes`.
-/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace FormalRV.QParamSpecPPM.HRegion

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.CheckedCompilation
open FormalRV.QParamSpecPPM.QuarterFrameClosure

def clean (M MB : Nat) : List Nat := [M, MB, MB+1, MB+2, MB+3, MB+4, MB+5, MB+6, MB+7, MB+8]
def privateWires (AB MB k : Nat) : List Nat := [AB+k, MB+3*k, MB+3*k+1, MB+3*k+2]

noncomputable def command (dim Q AB MB M : Nat) : BaseCom dim :=
  hCellComC dim Q M AB MB (MB+1) (MB+2) (AB+1) (MB+3) (MB+4) (MB+5)
    (AB+2) (MB+6) (MB+7) (MB+8)

noncomputable def leafJunk (dim AB MB k : Nat) : DensityMat dim → DensityMat dim :=
  qrJunk dim (AB+k) (MB+3*k) (MB+3*k+1) (MB+3*k+2)

noncomputable def junk (dim AB MB : Nat) : DensityMat dim → DensityMat dim :=
  (leafJunk dim AB MB 2 ∘ leafJunk dim AB MB 1) ∘ leafJunk dim AB MB 0

theorem lowering (dim Q AB MB M : Nat) (hQ : Q < AB) (hAR : AB+3 ≤ MB)
    (hRM : MB+9 ≤ M) (hM : M < dim) :
    LowersUpToJunkOn (clean M MB) (command dim Q AB MB M)
      (Com.embedU (BaseUCom.H Q)) (junk dim AB MB) := by
  have hlt : ∀ w ∈ [Q,M,AB,MB,MB+1,MB+2,AB+1,MB+3,MB+4,MB+5,AB+2,MB+6,MB+7,MB+8],
      w < dim := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  have hnd : [Q,M,AB,MB,MB+1,MB+2,AB+1,MB+3,MB+4,MB+5,AB+2,MB+6,MB+7,MB+8].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    repeat' apply And.intro
    all_goals first | trivial | omega
  simpa only [command, clean, junk, leafJunk, hCellJunk, Nat.reduceMul,
    Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] using!
    hCell_encapsulates dim Q M AB MB (MB+1) (MB+2) (AB+1) (MB+3) (MB+4) (MB+5)
      (AB+2) (MB+6) (MB+7) (MB+8) hlt hnd

theorem leaf_preserves (dim AB MB k : Nat) (hk : k < 3) (hMB : MB+9 ≤ dim)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ w ∈ W, w ∉ privateWires AB MB k)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) :
    CleanOn dim W (leafJunk dim AB MB k ρ) := by
  apply qrJunk_keeps_clean (by omega) ?_ ρ hρ
  intro w hw
  exact ⟨hW w hw, by
    simpa only [privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or] using! hs w hw⟩

theorem junk_preserves (dim AB MB : Nat) (hMB : MB+9 ≤ dim)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ k < 3, ∀ w ∈ W, w ∉ privateWires AB MB k)
    (ρ : DensityMat dim) (hρ : CleanOn dim W ρ) : CleanOn dim W (junk dim AB MB ρ) := by
  have h0 := leaf_preserves dim AB MB 0 (by omega) hMB W hW (hs 0 (by omega)) ρ hρ
  have h1 := leaf_preserves dim AB MB 1 (by omega) hMB W hW (hs 1 (by omega)) _ h0
  have h2 := leaf_preserves dim AB MB 2 (by omega) hMB W hW (hs 2 (by omega)) _ h1
  rw [junk, Function.comp_apply, Function.comp_apply]
  exact h2

theorem command_preserves (dim Q AB MB M : Nat) (hQ : Q < AB)
    (hAR : AB+3 ≤ MB) (hRM : MB+9 ≤ M) (hM : M < dim)
    (W : List Nat) (hW : ∀ w ∈ W, w < dim)
    (hs : ∀ k < 3, ∀ w ∈ W, w ∉ privateWires AB MB k) (hq : ∀ w ∈ W, w ≠ Q)
    (ρ : DensityMat dim) (hρ : CleanOn dim (clean M MB) ρ) (hV : CleanOn dim W ρ) :
    CleanOn dim W (c_eval (command dim Q AB MB M) ρ) := by
  rw [lowering dim Q AB MB M hQ hAR hRM hM ρ hρ]
  apply junk_preserves dim AB MB (by omega) W hW hs
  exact cleanOn_c_eval_of_fresh hW (Com.embedU (BaseUCom.H Q)) (fun w hw => hq w hw) hV

private theorem leaf_frame (dim AB MB M : Nat) (hAR : AB+3 ≤ MB)
    (hRM : MB+9 ≤ M) (hM : M < dim) (data : List Nat)
    (k : Nat) (hk : k < 3) (hs : ∀ w ∈ privateWires AB MB k, w ∉ data) :
    FrameClosedOn dim data [MB+3*k] (leafJunk dim AB MB k) :=
  quarter_frameClosed dim (AB+k) (MB+3*k) (MB+3*k+1) (MB+3*k+2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    data [MB+3*k] hs (by simp)

private theorem clean_reset {dim : Nat} (M MB k : Nat) (hk : k < 3)
    (ρ : DensityMat dim) (hρ : CleanOn dim (clean M MB) ρ) :
    CleanOn dim [MB+3*k] ρ := by
  apply cleanOn_mono ?_ hρ
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  simp only [clean, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem keeps_reset (dim AB MB : Nat) (hAR : AB+3 ≤ MB) (hMB : MB+9 ≤ dim)
    (i j : Nat) (hi : i < 3) (hj : j < 3) (hij : i < j)
    (ρ : DensityMat dim) (hρ : CleanOn dim [MB+3*j] ρ) :
    CleanOn dim [MB+3*j] (leafJunk dim AB MB i ρ) := by
  apply leaf_preserves dim AB MB i hi hMB _ ?_ ?_ ρ hρ
  · intro w hw; obtain rfl := List.mem_singleton.mp hw; omega
  · intro w hw; obtain rfl := List.mem_singleton.mp hw
    simp only [privateWires, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega

private theorem frame_three {dim : Nat} (data W W0 W1 W2 : List Nat)
    (J0 J1 J2 : DensityMat dim → DensityMat dim)
    (h0 : FrameClosedOn dim data W0 J0) (h1 : FrameClosedOn dim data W1 J1)
    (h2 : FrameClosedOn dim data W2 J2)
    (hc0 : ∀ ρ, CleanOn dim W ρ → CleanOn dim W0 ρ)
    (hc1 : ∀ ρ, CleanOn dim W ρ → CleanOn dim W1 (J0 ρ))
    (hc2 : ∀ ρ, CleanOn dim W ρ → CleanOn dim W2 (J1 (J0 ρ))) :
    FrameClosedOn dim data W ((J2 ∘ J1) ∘ J0) := by
  intro ρ hρ
  exact (h2 _ (hc2 ρ hρ)).trans ((h1 _ (hc1 ρ hρ)).trans (h0 ρ (hc0 ρ hρ)))

theorem frame_closed (dim AB MB M : Nat) (hAR : AB+3 ≤ MB)
    (hRM : MB+9 ≤ M) (hM : M < dim) (data : List Nat)
    (hs : ∀ k < 3, ∀ w ∈ privateWires AB MB k, w ∉ data) :
    FrameClosedOn dim data (clean M MB) (junk dim AB MB) := by
  exact frame_three data (clean M MB) [MB+3*0] [MB+3*1] [MB+3*2]
    (leafJunk dim AB MB 0) (leafJunk dim AB MB 1) (leafJunk dim AB MB 2)
    (leaf_frame dim AB MB M hAR hRM hM data 0 (by decide) (hs 0 (by decide)))
    (leaf_frame dim AB MB M hAR hRM hM data 1 (by decide) (hs 1 (by decide)))
    (leaf_frame dim AB MB M hAR hRM hM data 2 (by decide) (hs 2 (by decide)))
    (clean_reset M MB 0 (by decide))
    (fun ρ hρ => keeps_reset dim AB MB hAR (by omega) 0 1 (by decide) (by decide)
      (by decide) ρ (clean_reset M MB 1 (by decide) ρ hρ))
    (fun ρ hρ => keeps_reset dim AB MB hAR (by omega) 1 2 (by decide) (by decide)
      (by decide) _ (keeps_reset dim AB MB hAR (by omega) 0 2 (by decide) (by decide)
        (by decide) ρ (clean_reset M MB 2 (by decide) ρ hρ)))

theorem junk_commutes (dim AB MB : Nat) (hMB : MB+9 ≤ dim)
    (hAR : AB+3 ≤ MB) (C : BaseCom dim)
    (hfresh : ∀ k < 3, ∀ w ∈ privateWires AB MB k, ComFresh w C) :
    JunkCommutesWith (junk dim AB MB) C := by
  have hc (k : Nat) (hk : k < 3) : JunkCommutesWith (leafJunk dim AB MB k) C := by
    apply ResourceCommutation.quarter_commutes ?_ C (hfresh k hk)
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  exact junkCommutesWith_comp (hc 0 (by omega))
    (junkCommutesWith_comp (hc 1 (by omega)) (hc 2 (by omega)))

#verify_clean lowering
#verify_clean frame_closed
#verify_clean command_preserves
#verify_clean junk_commutes

end FormalRV.QParamSpecPPM.HRegion
