import FormalRV.Audit.Gidney2025.Semantic.Readout.Outcomes.HoareReadoutContracts
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphOutcomeConsume

/-!
# Conditional state and probability clauses of one X-readout run

This module shows that the conditional state and exact probability clauses describe the same parsed readout
run: `mx_outcomes_pin` pins the parsed outcome clause, `mx_semantic` gives the row's semantics, and
`mx_parsed_contract` ties every record and amplitude binder to the actual parsed gadget.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.Gidney2025.HoareReadoutContracts

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open ResourceProof (gDefs gGadgets)
open SemanticProof (gMxDescendingReq)
open ReadoutGraphAssertions (Values)

theorem mx_outcomes_pin : gMxDescendingReq.outcomes =
    .prCmp ReadoutGraphSourceCheck.recordBand (.var "mr")
      .eq ((SExpr.lit 1).div ((SExpr.lit 2).pow (.var "W"))) := rfl

theorem mx_semantic (F : Nat) (v : String → Nat) (c : Ctx) (hc : Values c v)
    (hr : c.recBase = v "top") (hm : v "mr" < 2 ^ v "W")
    (hreq : SProp'.holds gDefs (F + 2) c gMxDescendingReq.requires) :
    SourceSemanticAt gMxDescendingReq gDefs (F + 2) c (v "dim")
      (mxChain (v "dim") (v "base") (v "stride") (v "cb") (v "W")) :=
  ReadoutGraphSemantic.at_row F c v hc hr hm hreq

/-- Every record and amplitude binder is tied to the actual parsed gadget. -/
theorem mx_parsed_contract (F G : Nat) (v : String → Nat) (c : Ctx) (hc : Values c v)
    (hr : c.recBase = v "top") (env : VarEnv) (aenv : ArrEnv) :
    ∃ C : BaseCom (v "dim"),
      (elabAt gGadgets aenv (G + 6) env (.call gMxDescendingReq.unit
        [.lit (v "W"), .lit (v "base"), .lit (v "stride"), .lit (v "cb")] .idM)).toBaseCom
        aenv (v "dim") env 0 = some C ∧
      SourceRow gMxDescendingReq gDefs (F + 2) c (v "dim") C ∧
      underBinders gDefs (F + 2) gMxDescendingReq.binders c (fun cc ↦
        SProp'.holds gDefs (F + 2) cc gMxDescendingReq.requires →
          SourceSemanticAt gMxDescendingReq gDefs (F + 2) cc (v "dim") C) :=
  ReadoutGraphSemantic.parsed_rows F G c v hc hr env aenv

#verify_clean mx_outcomes_pin
#verify_clean mx_semantic
#verify_clean mx_parsed_contract

end FormalRV.Audit.Gidney2025.HoareReadoutContracts
