import FormalRV.QParamSpecPPM.CertifiedRightLoopRules

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedPacket
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

theorem deriveLoopH_intervals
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
    result.packet.lo env = ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae ∧
      result.packet.hi env = ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae +
        (recordPitch v hi count.records).eval env ctx.ae *
          (hi.eval env ctx.ae - lo.eval env ctx.ae) := by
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
    constructor
    · rfl
    · change ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae +
        (recordPitch v hi (mWidth c.out)).eval env ctx.ae *
          (hi.eval env ctx.ae - lo.eval env ctx.ae) = _
      rw [c.width_eq, hw]
#verify_clean deriveLoopH_intervals
end FormalRV.QParamSpecPPM.CertifiedPacket

