import FormalRV.QParamSpecPPM.CertifiedPacketLoops

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

theorem deriveLoopH_isSome
    {ctx : ProductionDraft.Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST}
    (v : String) (lo hi : GExpr)
    (count : CitedScopeSummary.Summary ctx.pgs tf ⟨.lit 0, []⟩ body)
    (child : (s : Scope) → (r : Cursor) →
      Option (Certificate ctx sf tf s r off src body))
    (pitch : GExpr)
    (hf : loopFootprint v hi count.after.next = some pitch)
    (hy : loopLayoutOK v lo s0.next pitch = true)
    (c : Certificate ctx sf tf
      ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩
      ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi count.records)), r0.cmap⟩
      off src body)
    (hc : child ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩
      ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi count.records)), r0.cmap⟩ =
        some c)
    (hw : c.width = count.records)
    (hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true) :
    (deriveLoop (s0 := s0) (r0 := r0) true v lo hi count child).isSome = true := by
  unfold deriveLoop
  split
  next hn => simp only [hf, reduceCtorEq] at hn
  next p hp =>
    have he : p = pitch := Option.some.inj (hp.symm.trans hf)
    subst p
    simp only [dif_pos hy, hc]
    dsimp only [Bind.bind, Option.bind]
    rw [dif_pos hw, dif_pos hb]
    rfl
#verify_clean deriveLoopH_isSome
end FormalRV.QParamSpecPPM.CertifiedPacket



set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

theorem deriveLoopH_conditions
    {ctx : ProductionDraft.Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST}
    (v : String) (lo hi : GExpr)
    (count : CitedScopeSummary.Summary ctx.pgs tf ⟨.lit 0, []⟩ body)
    (child : (s : Scope) → (r : Cursor) →
      Option (Certificate ctx sf tf s r off src body))
    (pitch : GExpr)
    (hf : loopFootprint v hi count.after.next = some pitch)
    (hy : loopLayoutOK v lo s0.next pitch = true)
    (c : Certificate ctx sf tf
      ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩
      ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi count.records)), r0.cmap⟩
      off src body)
    (hc : child ⟨addIndex s0.next (mulIndex (loopOrdinal v lo) pitch), []⟩
      ⟨.add r0.base (.mul (.sub (.var v) lo) (recordPitch v hi count.records)), r0.cmap⟩ =
        some c)
    (hw : c.width = count.records)
    (hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true)
    (result : Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeH v lo hi src) (.forRangeH v lo hi body))
    (built : deriveLoop true v lo hi count child = some result) (env : VarEnv) :
    result.packet.conditions env ↔
      let start := ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
      let step := (recordPitch v hi count.records).eval env ctx.ae
      let n := hi.eval env ctx.ae - lo.eval env ctx.ae
      ctx.D ≤ start ∧ start + step * n ≤ ctx.M ∧ ctx.M < ctx.dim ∧
        ∀ k < n,
          let inner := (v, lo.eval env ctx.ae + k) :: env
          off.eval inner ctx.ae = off.eval env ctx.ae ∧
          c.packet.lo inner = start + step * k ∧
          c.packet.hi inner = start + step * (k + 1) ∧ c.packet.conditions inner := by
  unfold deriveLoop at built
  split at built
  next hn => simp only [hf, reduceCtorEq] at hn
  next p hp =>
    have he : p = pitch := Option.some.inj (hp.symm.trans hf)
    subst p
    simp only [dif_pos hy, hc] at built
    dsimp only [Bind.bind, Option.bind] at built
    rw [dif_pos hw, dif_pos hb] at built
    cases Option.some.inj built
    dsimp only [forRangeH, CitedPacketDraft.forRangeH, atEntry, CitedPacketDraft.atEntry,
      CitedAllocationSummary.loopLayout, Certificate.scopeSummary]
    rw [c.width_eq, hw]
#verify_clean deriveLoopH_conditions
end FormalRV.QParamSpecPPM.CertifiedPacket


