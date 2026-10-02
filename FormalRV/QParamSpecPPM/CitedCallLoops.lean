import FormalRV.QParamSpecPPM.CitedCallPacket

/-! Parametric loop composition over retained calls. The unconditional layout comes from
syntax certificates; the body packet is required only for runtime indices. The existing
resource-capsule fold supplies the entire error and amplification recurrence. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedCallPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)
open FormalRV.QParamSpecPPM.ApproximateRegionComposition
open FormalRV.QParamSpecPPM.Junk

theorem Packet.forRange {gs pgs sf tf cfg s0 r0 ae dim env off D M r pitch src body v lo hi}
    (layout : LoopLayout pgs tf cfg s0 r0 v lo hi body)
    (P S : Nat → BaseCom dim) (J : Nat → DensityMat dim → DensityMat dim) (b : Nat → Bounds)
    (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
    (child : ∀ k < hi.eval env ae - lo.eval env ae,
      Packet gs pgs sf tf cfg layout.inside layout.bodyScope
        layout.recordInside layout.bodyAfter ae dim ((v, lo.eval env ae + k) :: env)
        off D M (r + pitch * k) (r + pitch * (k + 1)) src body (P k) (S k) (J k) (b k)) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 layout.after r0 layout.recordAfter ae dim env
      off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      (.forRange v lo hi src) (.forRange v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (P k)) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae - lo.eval env ae)) id)
      (Bounds.loop b (hi.eval env ae - lo.eval env ae)) :=
  ⟨SourceExecution.At.forRange v lo hi S (fun k hk ↦ (child k hk).source),
    .forRange P layout (fun k hk ↦ (child k hk).target),
    fold dim D M r pitch _ P S J (fun k ↦ (b k).error) (fun k ↦ (b k).targetAmp)
      (fun k ↦ (b k).idealAmp) (fun k ↦ (b k).junkAmp) hD hr hM
      (fun k hk ↦ (child k hk).region)⟩

#verify_clean Packet.forRange

theorem Packet.forRangeH {gs pgs sf tf cfg s0 r0 ae dim env off D M r pitch src body v lo hi}
    (layout : LoopLayout pgs tf cfg s0 r0 v lo hi body)
    (P S : Nat → BaseCom dim) (J : Nat → DensityMat dim → DensityMat dim) (b : Nat → Bounds)
    (hD : D ≤ r) (hr : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
    (child : ∀ k < hi.eval env ae - lo.eval env ae,
      Packet gs pgs sf tf cfg layout.inside layout.bodyScope
        layout.recordInside layout.bodyAfter ae dim ((v, lo.eval env ae + k) :: env)
        off D M (r + pitch * k) (r + pitch * (k + 1)) src body (P k) (S k) (J k) (b k)) :
    Packet gs pgs (sf + 1) (tf + 1) cfg s0 layout.after r0 layout.recordAfter ae dim env
      off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      (.forRangeH v lo hi src) (.forRangeH v lo hi body)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k C ↦ Com.useq (P k) C) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k C ↦ Com.useq (S k) C) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae - lo.eval env ae)) id)
      (Bounds.loop b (hi.eval env ae - lo.eval env ae)) :=
  ⟨SourceExecution.At.forRangeH v lo hi S (fun k hk ↦ (child k hk).source),
    .forRangeH P layout (fun k hk ↦ (child k hk).target),
    ScopedProgramComposition.region_foldr P S J (fun k ↦ (b k).error)
      (fun k ↦ (b k).targetAmp) (fun k ↦ (b k).idealAmp) (fun k ↦ (b k).junkAmp)
      hD hr hM (fun k hk ↦ (child k hk).region)⟩

#verify_clean Packet.forRangeH

end FormalRV.QParamSpecPPM.CitedCallPacket
