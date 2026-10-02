import FormalRV.QParamSpecPPM.CitedBackwardRun
import FormalRV.QParamSpecPPM.PrimitiveRunBackward

/-! A retained-call run draft with unit amplification, including both signs of T.
Its syntax, allocation metadata, and generated admission conditions are unchanged.
Only the quantitative bounds are sharpened using the concrete resource-channel proof. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedContractiveRun

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ProductionDraft (Context)
open FormalRV.QParamSpecPPM.ScopedRunIntervals (ancStart recordStart)
open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.ScopedProductionCore (Bounds)

noncomputable def runAt (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names)) :
    CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target :=
  CitedBackwardDraft.runAt ctx sf tf s0 s1 r0 off site src target closed scope

/-- The sharper draft requests exactly the established syntactic and scalar obligations. -/
theorem conditions_unchanged (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names)) :
    (runAt ctx sf tf s0 s1 r0 off site src target closed scope).conditions =
      (CitedBackwardDraft.runAt ctx sf tf s0 s1 r0 off site src target closed scope).conditions :=
  rfl

theorem bounds_exact (ctx : Context) (sf tf : Nat) (s0 s1 : Scope) (r0 : Cursor)
    (off site : GExpr) (src : Circ) (target : QParamPPMAST)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some ((ProductionDraft.run ctx sf r0 off site src).out, s1.next, s1.names))
    (env : VarEnv) :
    (runAt ctx sf tf s0 s1 r0 off site src target closed scope).bounds env = Bounds.exact :=
  rfl

#verify_clean runAt
#verify_clean conditions_unchanged
#verify_clean bounds_exact

end FormalRV.QParamSpecPPM.CitedContractiveRun
