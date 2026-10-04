import FormalRV.QParamSpecSys.Services.ServiceSweepAdmission
import FormalRV.QParamSpecSys.Certificate.ResourceReflection

/-! Store compact service inputs separately from the source syntax. These declarations contain
candidate data only. Their equality to the original machine weights and the sweep's acceptance
must both be proved in the kernel before the existing admission rules can be used. -/
namespace FormalRV.QParamSpecSys.ServiceSweepAssembly
open Lean Elab Command Term Meta
set_option autoImplicit false

deriving instance Lean.ToExpr for ServiceSweep.Claim

syntax "sys_service_claims " ident " := " term : command

elab_rules : command
  | `(sys_service_claims $name:ident := $input:term) => liftTermElabM do
    let type := toTypeExpr (List ServiceSweep.Claim)
    let expression ← Term.elabTermEnsuringType input type
    Term.synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    let claims ← unsafe Meta.evalExpr (List ServiceSweep.Claim) type expression
    let root := (← getCurrNamespace) ++ name.getId
    let mut remaining := claims
    let mut chunks : Array Expr := #[]
    while !remaining.isEmpty do
      let chunk := root ++ Name.mkSimple s!"chunk_{chunks.size}"
      Lean.addAndCompile (.defnDecl {
        name := chunk, levelParams := [], type, value := toExpr (remaining.take 64)
        hints := .regular 0, safety := .safe })
      chunks := chunks.push (mkConst chunk)
      remaining := remaining.drop 64
    let mut value := toExpr ([] : List ServiceSweep.Claim)
    for chunk in chunks.reverse do
      value := mkApp3 (mkConst ``List.append [levelZero])
        (mkConst ``ServiceSweep.Claim) chunk value
    Lean.addAndCompile (.defnDecl {
      name := root, levelParams := [], type, value, hints := .regular 0, safety := .safe })

end FormalRV.QParamSpecSys.ServiceSweepAssembly
