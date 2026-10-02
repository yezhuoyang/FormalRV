import FormalRV.QParamSpecPPM.CertifiedBackwardLoop

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedBackwardLocal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

/-- Expose the descending loop's admission rule without unfolding its generated body. -/
theorem deriveLoop_conditions
    {ctx : ProductionDraft.Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST}
    (v : String) (hi : GExpr)
    (count : CitedScopeSummary.Summary ctx.pgs tf ⟨.lit 0, []⟩ body)
    (child : (s : Scope) → (r : Cursor) →
      Option (Certificate ctx sf tf s r off src body))
    (pitch : GExpr)
    (hf : loopFootprint v hi count.after.next = some pitch)
    (hy : loopLayoutOK v (.lit 0) s0.next pitch = true)
    (c : Certificate ctx sf tf
      ⟨addIndex s0.next (mulIndex (.var v) pitch), []⟩
      ⟨.add r0.base (.mul (.var v) (recordPitch v hi count.records)), r0.cmap⟩
      off src body)
    (hc : child ⟨addIndex s0.next (mulIndex (.var v) pitch), []⟩
      ⟨.add r0.base (.mul (.var v) (recordPitch v hi count.records)), r0.cmap⟩ = some c)
    (hw : c.width = count.records)
    (hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true)
    (result : Certificate ctx (sf + 1) (tf + 1) s0 r0 off
      (.forRangeDown v hi src) (.forRangeDown v hi body))
    (built : deriveLoop v hi count child = some result) (env : VarEnv) :
    result.packet.conditions env ↔
      let start := ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
      let step := (recordPitch v hi count.records).eval env ctx.ae
      let n := hi.eval env ctx.ae
      ctx.D ≤ ctx.mb.eval env ctx.ae ∧ ctx.mb.eval env ctx.ae ≤ start ∧
        start + step * n ≤ ctx.M ∧ ctx.M < ctx.dim ∧ ∀ k < n,
          let inner := (v, k) :: env
          off.eval inner ctx.ae = off.eval env ctx.ae ∧
          ctx.mb.eval inner ctx.ae = ctx.mb.eval env ctx.ae ∧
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
    dsimp only [forRangeDown, CitedBackwardDraft.forRangeDown, atEntry,
      CitedAllocationSummary.downLayout, Certificate.forget,
      CertifiedPacket.Certificate.scopeSummary, CitedPacketDraft.ofDraft,
      CitedCallDraft.ofBackward]
    rw [c.width_eq, hw]

#verify_clean deriveLoop_conditions
end FormalRV.QParamSpecPPM.CertifiedBackwardLocal
