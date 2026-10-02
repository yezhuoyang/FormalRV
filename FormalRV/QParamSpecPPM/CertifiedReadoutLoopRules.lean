import FormalRV.QParamSpecPPM.CertifiedReadoutLoop
import FormalRV.QParamSpecPPM.CertifiedLoopIntervals
import FormalRV.QParamSpecPPM.CertifiedLoopMetadata

/-! Physical conditions and allocator exits for a printed corrected-readout loop. Conditions
are projected from the certified producer, including preservation under the loop binder. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedReadoutLoop
open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation ScopedCalls ToCirc
open ProductionDraft (Context)

theorem conditions_iff (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q r hygiene).packet.conditions env ↔
      let start := ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae
      ctx.D ≤ start ∧ start ≤ ctx.M ∧ ctx.M < ctx.dim ∧
        ∀ k < hi.eval env ctx.ae - lo.eval env ctx.ae,
          let inner := (v, lo.eval env ctx.ae + k) :: env
          off.eval inner ctx.ae = off.eval env ctx.ae ∧
          ctx.mb.eval inner ctx.ae + a.base.eval inner ctx.ae = start ∧
          (ProductionDraft.printedMeasure ctx sf a off s.next q r).conditions inner := by
  have h := CertifiedPacket.deriveLoop_conditions
    (ctx := ctx) (sf := sf + 3) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf q r) (child ctx sf tf off q r)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q r hygiene) (Option.some_get _).symm env
  simpa [count, CertifiedPrintedMeasurement.readout, CitedContractiveMeasurement.readout,
    ProductionDraft.printedMeasure, ScopedRunIntervals.recordStart,
    ProductionDraft.Context.cfgAt, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval] using h

theorem intervals (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) (env : VarEnv) :
    (certificate ctx sf tf s a off v lo hi q r hygiene).packet.lo env =
        ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae ∧
      (certificate ctx sf tf s a off v lo hi q r hygiene).packet.hi env =
        ctx.mb.eval env ctx.ae + a.base.eval env ctx.ae := by
  have h := CertifiedPacket.deriveLoop_intervals
    (ctx := ctx) (sf := sf + 3) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf q r) (child ctx sf tf off q r)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q r hygiene) (Option.some_get _).symm env
  simpa [count, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    FormalRV.Symbolic.NExpr.freeVars, nexpr_eval] using h

theorem exits (ctx : Context) (sf tf : Nat) (s : Scope) (a : Cursor)
    (off : GExpr) (v : String) (lo hi q r : GExpr)
    (hygiene : loopLayoutOK v lo s.next (.lit 0) = true) :
    (certificate ctx sf tf s a off v lo hi q r hygiene).packet.after =
        ⟨addIndex s.next (mulIndex (.sub hi lo) (.lit 0)), []⟩ ∧
      (certificate ctx sf tf s a off v lo hi q r hygiene).packet.records =
        ⟨.add a.base (.mul (.sub hi lo) (.add (.lit 0) (.lit 0))), a.cmap⟩ := by
  exact CertifiedPacket.deriveLoop_metadata
    (ctx := ctx) (sf := sf + 3) (tf := tf + 3) (s0 := s) (r0 := a)
    v lo hi (count ctx tf q r) (child ctx sf tf off q r)
    (.lit 0) rfl hygiene _ rfl rfl rfl
    (certificate ctx sf tf s a off v lo hi q r hygiene) (Option.some_get _).symm

#verify_clean conditions_iff
#verify_clean intervals
#verify_clean exits
end FormalRV.QParamSpecPPM.CertifiedReadoutLoop
