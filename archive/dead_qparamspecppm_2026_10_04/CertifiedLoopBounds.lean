import FormalRV.QParamSpecPPM.CertifiedPacketLoops
import FormalRV.QParamSpecPPM.CertifiedBackwardLoop
import FormalRV.QParamSpecPPM.CitedUnitBounds

/-! Quantitative projections of successful loop compilation. Every component of Bounds,
including nonzero error, follows the existing packet recurrence in the loop's actual order. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc ScopedProductionCore

namespace CertifiedPacket

theorem deriveLoop_bounds
    {ctx : ProductionDraft.Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST}
    (right : Bool) (v : String) (lo hi : GExpr)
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
      (if right then .forRangeH v lo hi src else .forRange v lo hi src)
      (if right then .forRangeH v lo hi body else .forRange v lo hi body))
    (built : deriveLoop right v lo hi count child = some result) (env : VarEnv) :
    result.packet.bounds env = Bounds.loop
      (fun k ↦ c.packet.bounds ((v, lo.eval env ctx.ae + k) :: env))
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
    cases right <;> cases Option.some.inj built <;> rfl

#verify_clean deriveLoop_bounds
end CertifiedPacket

namespace CertifiedBackwardLocal

theorem deriveLoop_bounds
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
    result.packet.bounds env =
      Bounds.down (fun k ↦ c.packet.bounds ((v, k) :: env)) (hi.eval env ctx.ae) := by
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
    rfl

#verify_clean deriveLoop_bounds
end CertifiedBackwardLocal
end FormalRV.QParamSpecPPM
