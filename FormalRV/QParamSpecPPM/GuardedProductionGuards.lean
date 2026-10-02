import FormalRV.QParamSpecPPM.GuardedProductionStructure

/-! Small projection rules keep generated record checks independent of large allocation
proof terms. They simplify retained-control lists without unfolding the quantum summaries. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedProductionDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

@[simp] theorem of_plain_guards {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : ProductionDraft.Draft ctx sf st (.lit 0) src) (env : VarEnv) :
    (of_plain d).guards env = [] := rfl

@[simp] theorem cif_guards {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (r : GExpr) (d : Draft ctx sf st src) (env : VarEnv) :
    (cif r d).guards env = r.eval env ctx.ae :: d.guards env := rfl

@[simp] theorem seq_guards {ctx : Context} {sf : Nat} {st : Cursor} {a b : Circ}
    (x : Draft ctx sf st a) (y : Draft ctx sf x.after b) (env : VarEnv) :
    (seq x y).guards env = x.guards env ++ y.guards env := rfl

@[simp] theorem targetAssociation_guards {ctx : Context} {sf : Nat} {st : Cursor} {src : Circ}
    (d : Draft ctx sf st src) (out : QParamPPMAST)
    (shape : Nonempty (AllocatedAssociation.Shape d.out out)) (env : VarEnv) :
    (targetAssociation d out shape).guards env = d.guards env := rfl

#verify_clean of_plain_guards
#verify_clean cif_guards
#verify_clean seq_guards
#verify_clean targetAssociation_guards

end FormalRV.QParamSpecPPM.GuardedProductionDraft
