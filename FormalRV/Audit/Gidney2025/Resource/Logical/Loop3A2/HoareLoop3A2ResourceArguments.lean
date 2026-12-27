import FormalRV.Audit.Gidney2025.Resource.Logical.Loop3A2.HoareLoop3A2CallCost

/-!
# Third-loop A2 repair: the price at the ledger's argument interface

This module prices the repaired third-loop step at the resource ledger's expression interface: all thirteen
arguments are evaluated in the caller's environment (`values`, `argument_values`), and `call_cost` gives the
step call's price there.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareLoop3A2ResourceArguments

open FormalRV.QParam FormalRV.Shor.Program.GateLang
open HoareLoop3A2Calls (candidate)
open HoareLoop3StepCall (params)
open ResourceProof (l3StepCoreCost cxTableN)

def values (aenv : ArrEnv) (env : VarEnv)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) : String → Nat
  | "w3" => wE.eval env aenv
  | "ell" => eE.eval env aenv
  | "modulus" => mdE.eval env aenv
  | "dlogBase" => dbE.eval env aenv
  | "resBase" => rbE.eval env aenv
  | "addrBase" => abE.eval env aenv
  | "ppBase" => pbE.eval env aenv
  | "helpBase" => hbE.eval env aenv
  | "j" => jE.eval env aenv
  | "k" => kE.eval env aenv
  | "tOff" => tE.eval env aenv
  | "rslot" => rsE.eval env aenv
  | "cb" => cbE.eval env aenv
  | _ => 0

theorem argument_values (aenv : ArrEnv) (env : VarEnv)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr) :
    [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE].map
      (fun x ↦ x.eval env aenv) =
        params.map (values aenv env wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE) := rfl

theorem call_cost {aenv : ArrEnv} (env lenv : VarEnv) (G : Nat)
    (wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true) (w e md tv : Nat) (tb : Nat → Nat)
    (htb : aenv.find? (fun p ↦ p.1 == "Tanf") = some ("Tanf", tb))
    (hwE : wE.eval env aenv = w) (heE : eE.eval env aenv = e + 1)
    (hmdE : mdE.eval env aenv = md) (htE : tE.eval env aenv = tv) (hw : 1 ≤ w) :
    (elabAt candidate aenv (G + 45) env
      (.call "gLoop3Step" [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE]
        m)).costN? 0 lenv aenv =
      some (l3StepCoreCost w e tv md tb + { cliff := cxTableN (2 * w) (e + 2) tv tb }) := by
  let v := values aenv env wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE
  have he : v "ell" = e + 1 := heE
  have hw' : 0 < v "w3" := by change 0 < wE.eval env aenv; omega
  have hc := HoareLoop3A2CallCost.call_cost G v e he hw' aenv env lenv
    [wE, eE, mdE, dbE, rbE, abE, pbE, hbE, jE, kE, tE, rsE, cbE]
    (argument_values aenv env wE eE mdE dbE rbE abE pbE hbE jE kE tE rsE cbE) m hm tb htb
  simpa only [HoareLoop3A2Cost.cost, v, values, hwE, hmdE, htE] using! hc

#verify_clean argument_values
#verify_clean call_cost

end FormalRV.Audit.Gidney2025.HoareLoop3A2ResourceArguments
