import FormalRV.QParamSpecPPM.ScopedGuardedLoops

/-! Right-associated parametric loops retain their execution order, record layout, guarded
frame contract, and complete approximation recurrence. The existing ascending loop capsule
supplies the proof; command association is changed using the proved fold equivalence. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem region_foldr {dim D M r pitch n : Nat} (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (G : Nat → List Nat)
    (hr : D ≤ r) (hb : r + pitch * n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D M (r + pitch * k) (r + pitch * (k + 1))
      (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < n → ReadsOnly (G i) (S j)) :
    Capsule dim D M r (r + pitch * n) ((List.range n).flatMap G)
      ((List.range n).foldr (fun k C ↦ Com.useq (F k) C) Com.cskip)
      ((List.range n).foldr (fun k C ↦ Com.useq (S k) C) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  have h := GuardedRegionComposition.range dim D M r pitch n G F S J ε K L B hr hb hM hc hread
  have evalP := fun ρ ↦ StructuralApproximation.eval_foldl_eq_foldr F (List.range n) Com.cskip ρ
  have evalS := fun ρ ↦ StructuralApproximation.eval_foldl_eq_foldr S (List.range n) Com.cskip ρ
  simp only [c_eval_skip] at evalP evalS
  refine {
    ordered := h.ordered, record_after := h.record_after, record_before := h.record_before,
    syndrome_lt := h.syndrome_lt, guards_lt := h.guards_lt, lowering := ?_, source_fresh := ?_, commutes := h.commutes,
    preserves_future := h.preserves_future, command_preserves := ?_, frame := h.frame,
    classical_preserves := h.classical_preserves,
    resource_local := h.resource_local, error_nonneg := h.error_nonneg,
    target_amp_nonneg := h.target_amp_nonneg, ideal_amp_nonneg := h.ideal_amp_nonneg,
    junk_amp_nonneg := h.junk_amp_nonneg, target_bound := ?_, ideal_lipschitz := ?_,
    junk_lipschitz := h.junk_lipschitz }
  · intro ρ hρ
    simpa only [evalP, evalS] using h.lowering ρ hρ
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
    simpa only [evalP] using h.command_preserves x y hx hy ρ hρ hV
  · intro ρ hρ
    simpa only [evalP] using h.target_bound ρ hρ
  · intro σ τ
    simpa only [evalS] using h.ideal_lipschitz σ τ

#verify_clean region_foldr

end FormalRV.QParamSpecPPM.GuardedRegionComposition

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem Packet.forRangeH {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M : Nat} {body : Circ}
    {target : QParamPPMAST} (v : String) (lo hi : GExpr) (bodyAfter : Cursor) (bodyCirc : Circ)
    (r pitch : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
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
        (r + pitch * k) (r + pitch * (k + 1)) (G k) body target (F k) (S k) (J k)
        (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < hi.eval env ae - lo.eval env ae → ReadsOnly (G i) (S j)) :
    Packet gs (sf + 1) cfg s0
      ⟨.add s0.base (.mul (.sub hi lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
      ae dim env off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap G)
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
    GuardedRegionComposition.region_foldr F S J ε K L B G hr hb hM
      (fun k hk ↦ (hbody k hk).region) hread⟩

#verify_clean Packet.forRangeH

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
