import FormalRV.QParamSpecPPM.GuardedSameRegion
import FormalRV.QParamSpecPPM.ScopedCheckedRunLoops

/-! Actual descending execution with an empty per-iteration private-record interval. The
body can retain classical controls and approximation; all allocator syntax remains checked. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)
open FormalRV.QParamSpecPPM.ScopedCheckedRunLoops (inside finish)

theorem Packet.forRangeDown_same
    {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {st : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M : Nat}
    {body : Circ} {out : QParamPPMAST}
    (v : String) (hi : GExpr) (after : Cursor) (bodyCirc : Circ) (r : Nat)
    (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (layout : recordLayoutOK v hi out = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (inside st v hi out).base st.cmap out = some (bodyCirc, after.base, after.cmap))
    (hD : D ≤ r) (hb : r ≤ M) (hM : M < dim)
    (hbody : ∀ k < hi.eval env ae,
      Packet gs sf cfg (inside st v hi out) after ae dim ((v, k) :: env) off D M r r
        (G k) body out (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, j < i → i < hi.eval env ae → ReadsOnly (G i) (S j)) :
    Packet gs (sf+1) cfg st (finish st v hi out) ae dim env off D M r r
      ((List.range (hi.eval env ae)).reverse.flatMap G)
      (.forRangeDown v hi body) (.forRangeDown v hi out)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae)).reverse id)
      (errorFoldL ε L K (List.range (hi.eval env ae)).reverse 0 1)
      (ampFoldL K (List.range (hi.eval env ae)).reverse 1)
      (ampFoldL L (List.range (hi.eval env ae)).reverse 1)
      (ampFoldL B (List.range (hi.eval env ae)).reverse 1) :=
  ⟨SourceExecution.At.forRangeDown v hi S (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRangeDown_bounded v hi out F bodyCirc layout hsyntax
      (fun k hk ↦ (hbody k hk).allocated),
    same_down G F S J ε K L B hD hb hM (fun k hk ↦ (hbody k hk).region) hread⟩

#verify_clean Packet.forRangeDown_same

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
