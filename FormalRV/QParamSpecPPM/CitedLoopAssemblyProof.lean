import FormalRV.QParamSpecPPM.CitedLoopDraft

/-! Prove assembly acceptance from cursor equations. Symbolic layout comparisons need not
reduce to a Boolean in the kernel: the checked equalities discharge the existing assembler. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedLoopDraft

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedCallDraft
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

def assembleChecked {ctx : Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST} {v : String} {lo hi : GExpr}
    (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter) :
    Draft ctx (sf + 1) (tf + 1) s0 r0 off
      (if rightAssociated then .forRangeH v lo hi src else .forRange v lo hi src)
      (if rightAssociated then .forRangeH v lo hi body else .forRange v lo hi body) :=
  let start := fun env ↦ ctx.mb.eval env ctx.ae + r0.base.eval env ctx.ae
  let pitch := fun env ↦ (ToCirc.recordPitch v hi (ToCirc.mWidth layout.out)).eval env ctx.ae
  match rightAssociated with
  | true => CitedCallDraft.forRangeH layout d ancillas records start pitch
  | false => CitedCallDraft.forRange layout d ancillas records start pitch

theorem assemble_eq_some_checked {ctx : Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST} {v : String} {lo hi : GExpr}
    (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter) :
    assemble rightAssociated layout d =
      some (assembleChecked rightAssociated layout d ancillas records) := by
  cases rightAssociated <;> simp only [assemble, assembleChecked, ancillas, records, ↓reduceDIte]

theorem assemble_isSome {ctx : Context} {sf tf : Nat} {s0 : Scope} {r0 : Cursor}
    {off : GExpr} {src : Circ} {body : QParamPPMAST} {v : String} {lo hi : GExpr}
    (rightAssociated : Bool)
    (layout : LoopLayout ctx.pgs tf (ctx.cfgAt off) s0 r0 v lo hi body)
    (d : Draft ctx sf tf layout.inside layout.recordInside off src body)
    (ancillas : d.after = layout.bodyScope) (records : d.records = layout.bodyAfter) :
    (assemble rightAssociated layout d).isSome = true := by
  cases rightAssociated <;>
    simp only [assemble, ancillas, records, ↓reduceDIte, Option.isSome_some]

#verify_clean assemble_isSome
#verify_clean assembleChecked
#verify_clean assemble_eq_some_checked

end FormalRV.QParamSpecPPM.CitedLoopDraft
