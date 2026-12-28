import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3Step.HoareLoop3BodyCallCost
import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3Step.HoareLoop3BodyResource

/-!
# Third-loop step: the resource claims at the substituted call

This module proves `column`: all five parsed resource claims of the third-loop step hold of the
actual substituted step call, combining the call price of `HoareLoop3BodyCallCost` with the source
binding of `HoareLoop3BodyResource`.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareLoop3BodyCallResource

open FormalRV.QParam FormalRV.QParam.GateLang
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open HoareLoop3BodyResource (row defs count_parsed)
open HoareLoop3StepCall (params)
open ResourceProof (gCtxL3S gGadgets)

theorem column (G : Nat) (v : String → Nat) (e : Nat) (he : v "ell" = e + 1)
    (hw : 0 < v "w3") (aenv : ArrEnv) (env lenv : VarEnv)
    (args : List GExpr) (ha : args.map (fun x ↦ x.eval env aenv) = params.map v)
    (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (ht : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb)) :
    SpecCost lenv aenv (elabAt gGadgets aenv (G + 45) env (.call "gLoop3Step" args m))
      row defs 64 (gCtxL3S (v "dim") (v "w3") (e + 1) (v "modulus") (v "tOff") tb) :=
  SpecCost.intro (HoareLoop3BodyCallCost.call_cost G v e he hw aenv env lenv args ha m hm tb ht)
    (count_parsed (v "dim") (v "w3") e (v "modulus") (v "tOff") tb)

#verify_clean column

end FormalRV.Audit.Gidney2025.HoareLoop3BodyCallResource
