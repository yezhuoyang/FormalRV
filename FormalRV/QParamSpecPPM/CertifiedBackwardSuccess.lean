import FormalRV.QParamSpecPPM.CertifiedBackwardLoop

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedBackwardLocal
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc

theorem deriveLoop_isSome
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
      ⟨.add r0.base (.mul (.var v) (recordPitch v hi count.records)), r0.cmap⟩ =
        some c)
    (hw : c.width = count.records)
    (hb : (FormalRV.QParam.ExprBounds.upperBound v hi c.width).isSome = true) :
    (deriveLoop (s0 := s0) (r0 := r0) v hi count child).isSome = true := by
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
#verify_clean deriveLoop_isSome
end FormalRV.QParamSpecPPM.CertifiedBackwardLocal



