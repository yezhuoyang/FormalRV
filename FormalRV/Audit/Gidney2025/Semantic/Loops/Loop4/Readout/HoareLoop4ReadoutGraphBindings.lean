import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4FirstReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.Readout.HoareLoop4SecondReadoutGraph
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSemantic
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop1.Readout.HoareLoop1ReadoutContract

/-!
# Readout-graph bindings of the fourth step's parsed readout calls

This module binds both consumed readout rows and their outcomes to the fourth step's parsed readout calls.
`first_values` and `second_values` evaluate the call values, `first_rows` and `second_rows` supply the rows,
`gadget_agrees` identifies the `mxDescending` gadget with the checked readout source, `first_lower` and
`second_lower` give the lowerings, and `parsed_calls` binds both calls.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace FormalRV.Audit.Gidney2025

namespace Loop4ReadoutGraphBindings

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open HoareLoop4StepLowering
open HoareLoop4Admission (stepParameters)
open HoareLoop4AdderReadout (recordBase)
open HoareReadoutContracts (mxChain)
open ReadoutGraphSourceCheck (row)
open ReadoutGraphValues (defs)
open ReadoutGraphAssertions (Values)
open ReadoutGraphSemantic (absoluteContext absoluteValues)

theorem absolute_eq (v : String → Nat) (hv : v "top" = 0) : absoluteValues v = v := by
  funext s
  by_cases hs : s = "top"
  · subst s
    simp only [absoluteValues, ite_true, hv]
  · simp only [absoluteValues, hs, ite_false]

theorem first_values (c : Ctx) (v : String → Nat) :
    Values (absoluteContext c (Loop4FirstReadoutGraph.values v))
      (Loop4FirstReadoutGraph.values v) := by
  simpa only [absolute_eq (Loop4FirstReadoutGraph.values v) rfl] using!
    ReadoutGraphSemantic.absolute_values c (Loop4FirstReadoutGraph.values v)

theorem second_values (c : Ctx) (v : String → Nat) :
    Values (absoluteContext c (Loop4SecondReadoutGraph.values v))
      (Loop4SecondReadoutGraph.values v) := by
  simpa only [absolute_eq (Loop4SecondReadoutGraph.values v) rfl] using!
    ReadoutGraphSemantic.absolute_values c (Loop4SecondReadoutGraph.values v)

theorem first_rows (F : Nat) (c : Ctx) (v : String → Nat) :
    SourceRow row defs (F + 2) (absoluteContext c (Loop4FirstReadoutGraph.values v))
      (v "dim") (mx1Cmd v) ∧
    underBinders defs (F + 2) row.binders
      (absoluteContext c (Loop4FirstReadoutGraph.values v)) (fun cc ↦
        SProp'.holds defs (F + 2) cc row.requires →
          SourceSemanticAt row defs (F + 2) cc (v "dim") (mx1Cmd v)) :=
  ⟨ReadoutGraphSemantic.state_rows F _ (Loop4FirstReadoutGraph.values v)
      (first_values c v) rfl,
    ReadoutGraphSemantic.semantic_rows F _ (Loop4FirstReadoutGraph.values v)
      (first_values c v) rfl⟩

theorem second_rows (F : Nat) (c : Ctx) (v : String → Nat) :
    SourceRow row defs (F + 2) (absoluteContext c (Loop4SecondReadoutGraph.values v))
      (v "dim") (mx2Cmd v) ∧
    underBinders defs (F + 2) row.binders
      (absoluteContext c (Loop4SecondReadoutGraph.values v)) (fun cc ↦
        SProp'.holds defs (F + 2) cc row.requires →
          SourceSemanticAt row defs (F + 2) cc (v "dim") (mx2Cmd v)) :=
  ⟨ReadoutGraphSemantic.state_rows F _ (Loop4SecondReadoutGraph.values v)
      (second_values c v) rfl,
    ReadoutGraphSemantic.semantic_rows F _ (Loop4SecondReadoutGraph.values v)
      (second_values c v) rfl⟩

theorem gadget_agrees : GadgetEnv.find ReadoutGraphSourceCheck.gadgets "mxDescending" =
    GadgetEnv.find ResourceProof.gGadgets "mxDescending" := rfl

theorem first_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt ResourceProof.gGadgets aenv (G + 6) env
      (mx1.substE (substitution v))).toBaseCom aenv (v "dim") env 0 = some (mx1Cmd v) := by
  simp only [mx1, Circ.substE]
  apply HoareLoop1ReadoutContract.call_lower
  simp only [List.map_cons, List.map_nil, ev_width, ev_ab, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_record]
  simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem second_lower (G : Nat) (v : String → Nat) (aenv : ArrEnv) (env : VarEnv) :
    (elabAt ResourceProof.gGadgets aenv (G + 6) env
      (mx2.substE (substitution v))).toBaseCom aenv (v "dim") env 0 = some (mx2Cmd v) := by
  simp only [mx2, Circ.substE]
  apply HoareLoop1ReadoutContract.call_lower
  simp only [List.map_cons, List.map_nil, ev_width, ev_ab, FormalRV.Symbolic.NExpr.subst, nexpr_eval, ev_twoLk,
    mx2Base]
  simp [fE, substitution, params, stepParameters, FormalRV.Symbolic.NExpr.subst, nexpr_eval]

theorem parsed_calls (F G : Nat) (c : Ctx) (v : String → Nat) (aenv : ArrEnv)
    (env : VarEnv) :
    GadgetEnv.find ReadoutGraphSourceCheck.gadgets "mxDescending" =
      GadgetEnv.find ResourceProof.gGadgets "mxDescending" ∧
    (elabAt ResourceProof.gGadgets aenv (G + 6) env
      (mx1.substE (substitution v))).toBaseCom aenv (v "dim") env 0 = some (mx1Cmd v) ∧
    SourceRow row defs (F + 2) (absoluteContext c (Loop4FirstReadoutGraph.values v))
      (v "dim") (mx1Cmd v) ∧
    (elabAt ResourceProof.gGadgets aenv (G + 6) env
      (mx2.substE (substitution v))).toBaseCom aenv (v "dim") env 0 = some (mx2Cmd v) ∧
    SourceRow row defs (F + 2) (absoluteContext c (Loop4SecondReadoutGraph.values v))
      (v "dim") (mx2Cmd v) :=
  ⟨gadget_agrees, first_lower G v aenv env, (first_rows F c v).1,
    second_lower G v aenv env, (second_rows F c v).1⟩

#verify_clean absolute_eq
#verify_clean first_values
#verify_clean second_values
#verify_clean first_rows
#verify_clean second_rows
#verify_clean gadget_agrees
#verify_clean first_lower
#verify_clean second_lower
#verify_clean parsed_calls

end Loop4ReadoutGraphBindings

end FormalRV.Audit.Gidney2025
