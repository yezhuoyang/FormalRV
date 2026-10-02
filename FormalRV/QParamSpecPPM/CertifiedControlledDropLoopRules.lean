import FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals

/-! Allocator and admission projections for the approximate controlled-rotation loop. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc
open ProductionDraft (Context)

theorem conditions_iff (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.conditions env ↔
      let start := ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae
      ctx.D ≤ start ∧ start ≤ ctx.M ∧ ctx.M < ctx.dim ∧
        ∀ j < hi.eval env ctx.ae - lo.eval env ctx.ae,
          let inner := (v, lo.eval env ctx.ae + j) :: env
          off.eval inner ctx.ae = off.eval env ctx.ae ∧
          ctx.mb.eval inner ctx.ae + a.base.eval inner ctx.ae = start ∧
          off.eval inner ctx.ae + q.eval inner ctx.ae < ctx.D ∧
          off.eval inner ctx.ae + t.eval inner ctx.ae < ctx.D ∧
          q.eval inner ctx.ae ≠ t.eval inner ctx.ae ∧
          ctx.D ≤ ctx.mb.eval inner ctx.ae + a.base.eval inner ctx.ae ∧
          ctx.mb.eval inner ctx.ae + a.base.eval inner ctx.ae ≤ ctx.M ∧ ctx.M < ctx.dim := by
  have h := CertifiedPacket.deriveLoop_conditions
    (ctx := ctx) (sf := sf + 2) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf) (child ctx sf tf off q t k)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q t k hygiene) (Option.some_get _).symm env
  simpa [count, child, CertifiedControlledDrop.certificate, CitedPacketDraft.ofDraft,
    CitedCallDraft.ofLocal, ProductionDraft.targetAssociation, ProductionDraft.controlledRz,
    ScopedRunIntervals.recordStart, Context.cfgAt, recordPitch,
    FormalRV.QParam.ExprBounds.upperBound, FormalRV.Symbolic.NExpr.freeVars, nexpr_eval, and_assoc] using h

theorem intervals (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.lo env =
        ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae ∧
      (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.hi env =
        ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae := by
  have h := CertifiedPacket.deriveLoop_intervals
    (ctx := ctx) (sf := sf + 2) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf) (child ctx sf tf off q t k)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q t k hygiene) (Option.some_get _).symm env
  simpa [count, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval] using h

theorem exits (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q t k : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :
    (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.after =
        ⟨addIndex s.next (mulIndex (.sub hi lo) (.lit 0)), []⟩ ∧
      (certificate ctx sf tf s a off v lo hi q t k hygiene).packet.records =
        ⟨.add a.base (.mul (.sub hi lo)
          (.add (.lit 0) (.add (.lit 0) (.lit 0)))), a.cmap⟩ := by
  exact CertifiedPacket.deriveLoop_metadata
    (ctx := ctx) (sf := sf + 2) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf) (child ctx sf tf off q t k)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q t k hygiene) (Option.some_get _).symm

#verify_clean conditions_iff
#verify_clean intervals
#verify_clean exits
end FormalRV.QParamSpecPPM.CertifiedControlledDropLoop
