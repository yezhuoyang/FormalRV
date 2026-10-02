import FormalRV.QParamSpecPPM.GuardedBackwardLoops

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionBackward

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open FormalRV.QParamSpecPPM.GuardedRegionComposition (ReadsOnly)

theorem region_foldr {dim D R M r p n : Nat} (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ) (G : Nat → List Nat)
    (hD : D ≤ R) (hr : R ≤ r) (hb : r+p*n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D R M (r+p*k) (r+p*(k+1))
      (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < n → ReadsOnly (G i) (S j)) :
    Capsule dim D R M r (r+p*n) ((List.range n).flatMap G)
      ((List.range n).foldr (fun k C ↦ Com.useq (F k) C) Com.cskip)
      ((List.range n).foldr (fun k C ↦ Com.useq (S k) C) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  have h := range dim D R M r p n G F S J ε K L B hD hr hb hM hc hread
  refine {
    toCapsule := GuardedRegionComposition.region_foldr F S J ε K L B G (hD.trans hr)
      hb hM (fun k hk ↦ (hc k hk).toCapsule) hread
    record_floor := hr, floor_after_data := hD, preserves_past := h.preserves_past
    command_preserves_past := ?_ }
  intro x y hx hy ρ hρ hV
  have he := StructuralApproximation.eval_foldl_eq_foldr F (List.range n) Com.cskip ρ
  simpa only [he, c_eval_skip] using h.command_preserves_past x y hx hy ρ hρ hV

#verify_clean region_foldr

end FormalRV.QParamSpecPPM.GuardedRegionBackward
