import FormalRV.QParamSpecPPM.Certificates.StructuralApproximation

/-!
# Exact loop composition from local certificates

Zero-error local rules need only the existing clean-resource and commutation discipline.
Their loop has zero error without artificial norm-amplification obligations.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.StructuralApproximation

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open scoped Matrix.Norms.L2Operator

structure ExactLoopConditions {dim : Nat} (l : List Nat) (F S : Nat → BaseCom dim)
    (Jf : Nat → DensityMat dim → DensityMat dim) (W : Nat → List Nat)
    (W0 : List Nat) : Prop where
  commutes : ∀ k ∈ l, ∀ j ∈ l, JunkCommutesWith (Jf k) (S j)
  preserves : ∀ k ∈ l, ∀ j ∈ l, j ≠ k → ∀ ρ, CleanOn dim (W k) ρ →
    CleanOn dim (W j) ρ → CleanOn dim (W j) (c_eval (F k) ρ)
  clean_initial : ∀ k ∈ l, ∀ w ∈ W k, w ∈ W0

theorem ExactLoopConditions.fold {dim : Nat} {l : List Nat} {F S : Nat → BaseCom dim}
    {Jf : Nat → DensityMat dim → DensityMat dim} {W : Nat → List Nat} {W0 : List Nat}
    (h : ExactLoopConditions l F S Jf W W0) (hnd : l.Nodup)
    (hleaf : ∀ k ∈ l, ApproxLowersUpToJunkOn (W k) (F k) (S k) (Jf k) 0) :
    ApproxLowersUpToJunkOn W0 (l.foldl (fun acc k ↦ Com.useq acc (F k)) Com.cskip)
      (l.foldl (fun acc k ↦ Com.useq acc (S k)) Com.cskip) (junkFoldL Jf l id) 0 := by
  apply approxLowersUpToJunkOn_of_exact
  apply lowersUpToJunkOn_foldl F S Jf W l hnd ?_ h.commutes h.preserves
    Com.cskip Com.cskip id W0 (lowersUpToJunkOn_refl W0 Com.cskip)
    (fun _ _ ↦ junkCommutesWith_id _) ?_
  · intro k hk
    exact approxLowersUpToJunkOn_zero_iff.mp (hleaf k hk)
  · intro k hk ρ hρ
    exact cleanOn_mono (h.clean_initial k hk) hρ

end FormalRV.QParamSpecPPM.StructuralApproximation

#verify_clean FormalRV.QParamSpecPPM.StructuralApproximation.ExactLoopConditions.fold
