import FormalRV.QParamSpecPPM.GuardedProductionDraft

/-! Reusing identical output preserves the child conditions and allocation cursor. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.DraftReuseRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM FormalRV.QParamSpecPPM
open ContextualAllocation
open ProductionDraft (Context)

theorem plain_same {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : ProductionDraft.Draft ctx sf st (.lit 0) src) (next : GExpr) :
    ProductionFrontend.finishDraft d.out next d = some { d with next := next } := by
  simp only [ProductionFrontend.finishDraft, ↓reduceIte]

theorem guarded_same {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : GuardedProductionDraft.Draft ctx sf st src) (next : GExpr) :
    GuardedProductionDraft.finish d.out next d = some { d with next := next } := by
  simp only [GuardedProductionDraft.finish, ↓reduceIte]

#verify_clean plain_same
#verify_clean guarded_same

end FormalRV.Audit.CompilationApproximation_2026_09_05.DraftReuseRegression
