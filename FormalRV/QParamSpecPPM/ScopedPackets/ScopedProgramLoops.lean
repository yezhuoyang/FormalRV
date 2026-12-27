import FormalRV.QParamSpecPPM.ScopedPackets.ScopedProgramComposition
import FormalRV.QParamSpecPPM.Regions.ApproximateRegionBackward

/-!
# Right-associated and descending production loops

This module covers the other two production loop orders. The right-associated form
(`region_foldr`, `Packet.forRangeH`) changes command syntax but not execution order. Descending loops
execute high resource indices first and therefore use the stronger local preservation contract for both
earlier and later disjoint record intervals (`BackwardPacket`, `BackwardPacket.toPacket`,
`BackwardPacket.forRangeDown`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.ScopedProgramComposition

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition

theorem region_foldr {dim D M r pitch n : Nat} (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hr : D ≤ r) (hb : r + pitch * n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D M (r + pitch * k) (r + pitch * (k + 1))
      (F k) (S k) (J k) (ε k) (K k) (L k) (B k)) :
    Capsule dim D M r (r + pitch * n)
      ((List.range n).foldr (fun k C ↦ Com.useq (F k) C) Com.cskip)
      ((List.range n).foldr (fun k C ↦ Com.useq (S k) C) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  have h := ApproximateRegionComposition.fold dim D M r pitch n F S J ε K L B hr hb hM hc
  have evalP := fun ρ ↦ StructuralApproximation.eval_foldl_eq_foldr F (List.range n) Com.cskip ρ
  have evalS := fun ρ ↦ StructuralApproximation.eval_foldl_eq_foldr S (List.range n) Com.cskip ρ
  simp only [c_eval_skip] at evalP evalS
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before,
    syndrome_lt := h.syndrome_lt, lowering := ?_, source_fresh := ?_, commutes := h.commutes,
    preserves_future := h.preserves_future, command_preserves := ?_, frame := h.frame,
    resource_local := h.resource_local, error_nonneg := h.error_nonneg,
    target_amp_nonneg := h.target_amp_nonneg, ideal_amp_nonneg := h.ideal_amp_nonneg,
    junk_amp_nonneg := h.junk_amp_nonneg, target_bound := ?_, ideal_lipschitz := ?_,
    junk_lipschitz := h.junk_lipschitz }
  · intro ρ hρ
    simpa only [evalP, evalS] using! h.lowering ρ hρ
  · intro w hw
    have hf : ∀ k ∈ List.range n, ComFresh w (S k) :=
      fun k hk ↦ (hc k (List.mem_range.mp hk)).source_fresh w hw
    have freshFold (xs : List Nat) :
        (∀ k ∈ xs, ComFresh w (S k)) →
        ComFresh w (xs.foldr (fun k C ↦ Com.useq (S k) C) Com.cskip) := by
      induction xs with
      | nil => intro _; trivial
      | cons k ks ih =>
        intro hh
        exact ⟨hh k (by simp), ih (fun j hj ↦ hh j (by simp [hj]))⟩
    exact freshFold _ hf
  · intro x y hx hy ρ hρ hV
    simpa only [evalP] using! h.command_preserves x y hx hy ρ hρ hV
  · intro ρ hρ
    simpa only [evalP] using! h.target_bound ρ hρ
  · intro σ τ
    simpa only [evalS] using! h.ideal_lipschitz σ τ

theorem Packet.forRangeH {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M : Nat}
    {body : Circ} {target : QParamPPMAST}
    (v : String) (lo hi : GExpr) (bodyAfter : Cursor) (bodyCirc : Circ)
    (r pitch : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (layout : recordLayoutOK v hi target = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))))
      s0.cmap target = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hr : D ≤ r) (hb : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
    (hbody : ∀ k < hi.eval env ae - lo.eval env ae,
      Packet gs sf cfg
        ⟨.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
        bodyAfter ae dim ((v, lo.eval env ae + k) :: env) off D M
        (r + pitch * k) (r + pitch * (k + 1)) body target (F k) (S k) (J k)
        (ε k) (K k) (L k) (B k)) :
    Packet gs (sf + 1) cfg s0
      ⟨.add s0.base (.mul (.sub hi lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
      ae dim env off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      (.forRangeH v lo hi body) (.forRangeH v lo hi target)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k C ↦ Com.useq (F k) C) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldr
        (fun k C ↦ Com.useq (S k) C) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae - lo.eval env ae)) id)
      (errorFoldL ε L K (List.range (hi.eval env ae - lo.eval env ae)) 0 1)
      (ampFoldL K (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL L (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL B (List.range (hi.eval env ae - lo.eval env ae)) 1) :=
  ⟨SourceExecution.At.forRangeH v lo hi S (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRangeH_bounded v lo hi target F bodyCirc layout hsyntax
      (fun k hk ↦ (hbody k hk).allocated),
    region_foldr F S J ε K L B hr hb hM (fun k hk ↦ (hbody k hk).region)⟩

structure BackwardPacket (gs : GadgetEnv) (sf : Nat) (cfg : Placement) (before after : Cursor)
    (ae : ArrEnv) (dim : Nat) (env : VarEnv) (off D R M lo hi : Nat)
    (src : Circ) (target : QParamPPMAST) (Cp Cs : BaseCom dim)
    (J : DensityMat dim → DensityMat dim) (ε K L B : ℝ) : Prop where
  source : SourceExecution.At gs sf ae dim env off src Cs
  allocated : AllocatedAs cfg before after ae dim env target Cp
  region : ApproximateRegionBackward.Capsule dim D R M lo hi Cp Cs J ε K L B

theorem BackwardPacket.toPacket {gs : GadgetEnv} {sf : Nat} {cfg : Placement}
    {before after : Cursor} {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D R M lo hi : Nat}
    {src : Circ} {target : QParamPPMAST} {Cp Cs : BaseCom dim}
    {J : DensityMat dim → DensityMat dim} {ε K L B : ℝ}
    (h : BackwardPacket gs sf cfg before after ae dim env off D R M lo hi
      src target Cp Cs J ε K L B) :
    Packet gs sf cfg before after ae dim env off D M lo hi src target Cp Cs J ε K L B :=
  ⟨h.source, h.allocated, h.region.toCapsule⟩

theorem BackwardPacket.forRangeDown {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D R M : Nat}
    {body : Circ} {target : QParamPPMAST}
    (v : String) (hi : GExpr) (bodyAfter : Cursor) (bodyCirc : Circ)
    (r pitch : Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (layout : recordLayoutOK v hi target = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add s0.base (.mul (.var v) (recordPitch v hi (mWidth target))))
      s0.cmap target = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hD : D ≤ R) (hr : R ≤ r) (hb : r + pitch * hi.eval env ae ≤ M) (hM : M < dim)
    (hbody : ∀ k < hi.eval env ae,
      BackwardPacket gs sf cfg
        ⟨.add s0.base (.mul (.var v) (recordPitch v hi (mWidth target))), s0.cmap⟩
        bodyAfter ae dim ((v, k) :: env) off D R M
        (r + pitch * k) (r + pitch * (k + 1)) body target (F k) (S k) (J k)
        (ε k) (K k) (L k) (B k)) :
    BackwardPacket gs (sf + 1) cfg s0
      ⟨.add s0.base (.mul hi (recordPitch v hi (mWidth target))), s0.cmap⟩
      ae dim env off D R M r (r + pitch * hi.eval env ae)
      (.forRangeDown v hi body) (.forRangeDown v hi target)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range (hi.eval env ae)).reverse.foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae)).reverse id)
      (errorFoldL ε L K (List.range (hi.eval env ae)).reverse 0 1)
      (ampFoldL K (List.range (hi.eval env ae)).reverse 1)
      (ampFoldL L (List.range (hi.eval env ae)).reverse 1)
      (ampFoldL B (List.range (hi.eval env ae)).reverse 1) :=
  ⟨SourceExecution.At.forRangeDown v hi S (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRangeDown_bounded v hi target F bodyCirc layout hsyntax
      (fun k hk ↦ (hbody k hk).allocated),
    ApproximateRegionBackward.foldDown dim D R M r pitch _ F S J ε K L B hD hr hb hM
      (fun k hk ↦ (hbody k hk).region)⟩

#verify_clean region_foldr
#verify_clean Packet.forRangeH
#verify_clean BackwardPacket.toPacket
#verify_clean BackwardPacket.forRangeDown

end FormalRV.QParamSpecPPM.ScopedProgramComposition
