import FormalRV.Examples.CompilerExport.AllFixtures
import FormalRV.Compile.Execution.SourceExecution
import FormalRV.Compile.Execution.TargetExecution
import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Execution.ExecutionMatch

/-!
Independent finite execution controls for the actual exported source and target trees.
The projections below inspect operation order, addressed logical wires, and classical-record
provenance. They do not constitute the quantum simulation theorem: that theorem must relate
the full source and target interpreters under their checked operator contracts.
-/

namespace FormalRV.CompilerExportTests.ExecutionExpansionControls

open FormalRV.QParamPPM
open FormalRV.PPM.Prog (PKind)
open FormalRV.QParamQEC.Syntax (File CodeBlock)
open FormalRV.Compile.TranslationValidation (GroundFactor groundTarget)

namespace S
abbrev Action := FormalRV.Compile.SourceExecution.Action
abbrev expand := FormalRV.Compile.SourceExecution.expand
end S
namespace T
abbrev Action := FormalRV.Compile.TargetExecution.Action
abbrev Pair := FormalRV.Compile.TargetExecution.Pair
abbrev expand := FormalRV.Compile.TargetExecution.expand
abbrev called := FormalRV.Compile.TargetExecution.called
end T
namespace I
abbrev Context := FormalRV.QParamPPM.Instrument.Context
end I

private inductive Kind where
  | measurement | frame | conditional
  deriving DecidableEq, Repr

private structure View where
  kind : Kind
  factors : List (Nat × PKind)
  deriving DecidableEq, Repr

private def sourceFactors (ctx : I.Context) (factors : List PFactorS) :
    Option (List (Nat × PKind)) := factors.mapM fun factor =>
  match factor.reg with
  | .q => (ctx.place (ctx.index factor.qubit)).map fun wire => (wire, factor.kind)
  | .anc => none

private def sourceViews : S.Action → Option (List View)
  | .skip => some []
  | .leaf ctx (.meas wire _) => do
      let factors ← sourceFactors ctx [⟨wire, .z, .q⟩]
      return [⟨.measurement, factors⟩]
  | .leaf ctx (.measP factors _) => do
      let factors ← sourceFactors ctx factors
      return [⟨.measurement, factors⟩]
  | .leaf ctx (.frameP factors) => do
      let factors ← sourceFactors ctx factors
      return [⟨.frame, factors⟩]
  | .guard _ _ (.leaf ctx (.frameP factors)) => do
      let factors ← sourceFactors ctx factors
      return [⟨.conditional, factors⟩]
  | .seq first second => do return (← sourceViews first) ++ (← sourceViews second)
  | _ => none

private def targetFactors (code : CodeBlock) (factors : List GroundFactor) :
    Option (List (Nat × PKind)) := factors.mapM fun factor =>
  if factor.1 = "LogicData" then
    some (factor.2.1 * code.k + factor.2.2.1, factor.2.2.2)
  else none

private def targetView (code : CodeBlock) : T.Action → Option View
  | .measurement env protocol => do
      return ⟨.measurement, ← targetFactors code (groundTarget env protocol.target)⟩
  | .frame factors => do return ⟨.frame, ← targetFactors code factors⟩
  | .conditional _ factors => do return ⟨.conditional, ← targetFactors code factors⟩
  | .preparation _ _ _ => none

private def sourceActions (source : FormalRV.QParamQEC.Syntax.SourceFile)
    (vars : List (String × Nat)) : S.Action :=
  S.expand source.gadgets 8 { env := vars } (source.progBody.getD .nop)

private def targetActions (target : File) (vars : List (String × Nat)) :
    Except String (List T.Action) :=
  T.expand target.gadgets 1000 8 { environment := { vars := vars } } target.body.spine

private def expandedSource (source : FormalRV.QParamQEC.Syntax.SourceFile)
    (vars : List (String × Nat)) : Option (List View) := sourceViews (sourceActions source vars)

private def expandedTarget (target : File) (vars : List (String × Nat)) : Option (List View) := do
  let code ← target.codes.head?
  let actions ← (targetActions target vars).toOption
  actions.mapM (targetView code)

private def agree (source : FormalRV.QParamQEC.Syntax.SourceFile) (target : File)
    (vars : List (String × Nat)) : Bool :=
  match expandedSource source vars, expandedTarget target vars with
  | some left, some right => decide (left = right)
  | _, _ => false

private def sourceRecords : S.Action → Option (List (CReg × Nat))
  | .skip | .leaf _ (.frameP _) => some []
  | .leaf ctx (.meas _ record) => some [(CReg.c, ctx.index record)]
  | .leaf ctx (.measP _ record) => some [(record.reg, ctx.index record.idx)]
  | .guard ctx record (.leaf _ (.frameP _)) => some [(record.reg, ctx.index record.idx)]
  | .seq first second => do return (← sourceRecords first) ++ (← sourceRecords second)
  | _ => none

private def targetRecords (actions : List T.Action) : List T.Pair := actions.flatMap fun action =>
  match action with
  | .measurement env protocol =>
      let band := protocol.merged.mout.at env
      [(band.2 - 2, band.2)]
  | .conditional pair _ => [pair]
  | _ => []

private def targetRecordTrace (target : File) (vars : List (String × Nat)) :
    Option (List T.Pair) := (targetActions target vars).toOption.map targetRecords

private def resetViews (count : Nat) : List View := (List.range count).flatMap fun wire =>
  [⟨.measurement, [(wire, .z)]⟩, ⟨.conditional, [(wire, .x)]⟩]

private def loopVars : List (String × Nat) := [("n", 2)]
private def nestedVars : List (String × Nat) := [("n", 2), ("m", 2)]

theorem direct_loop_source_order :
    expandedSource DirectLoop.source loopVars = some (resetViews 2) := by decide
theorem direct_loop_target_order :
    expandedTarget DirectLoop.target loopVars = some (resetViews 2) := by decide
theorem retained_call_source_order :
    expandedSource ParametricLoopCall.source loopVars = some (resetViews 2) := by decide
theorem retained_call_target_order :
    expandedTarget ParametricLoopCall.target loopVars = some (resetViews 2) := by decide
theorem nested_call_source_order :
    expandedSource NestedLoopCall.source nestedVars = some (resetViews 4) := by decide
theorem nested_call_target_order :
    expandedTarget NestedLoopCall.target nestedVars = some (resetViews 4) := by decide

theorem nested_source_record_order :
    sourceRecords (sourceActions NestedLoopCall.source nestedVars) =
      some [(CReg.c, 0), (.c, 0), (.c, 1), (.c, 1), (.c, 2), (.c, 2), (.c, 3), (.c, 3)] := by decide
theorem nested_target_record_order :
    targetRecordTrace NestedLoopCall.target nestedVars =
      some [(4, 6), (4, 6), (10, 12), (10, 12), (16, 18), (16, 18), (22, 24), (22, 24)] := by decide

theorem call_source_registers_distinct :
    sourceRecords (sourceActions SourceRegisters.source []) =
      some [(CReg.c, 0), (.m, 0), (.c, 0), (.c, 0), (.m, 0)] := by decide
theorem call_target_register_provenance :
    targetRecordTrace SourceRegisters.target [] =
      some [(4, 6), (10, 12), (16, 18), (16, 18), (10, 12)] := by decide

theorem repeated_calls_agree : agree TwoCalls.source TwoCalls.target [] = true := by decide
theorem materialized_inverse_dispatch_agrees :
    agree MaterializedReverseCall.source MaterializedReverseCall.target [] = true := by decide
theorem steane_addressed_product_agrees :
    agree SteaneTwoBlockY.source SteaneTwoBlockY.target [] = true := by decide
theorem lp2_addressed_product_agrees :
    agree LP2ThreeLogicalProduct.source LP2ThreeLogicalProduct.target [] = true := by decide

theorem wrong_call_actual_changes_execution :
    agree WrongCallActual.source WrongCallActual.target loopVars = false := by decide
theorem wrong_data_base_changes_execution :
    agree WrongCallDataBase.source WrongCallDataBase.target loopVars = false := by decide
theorem wrong_family_is_not_data_execution :
    agree WrongCallFamily.source WrongCallFamily.target loopVars = false := by decide
theorem missing_nested_loop_changes_execution :
    agree LostNestedLoop.source LostNestedLoop.target nestedVars = false := by decide
theorem wrong_block_changes_execution :
    agree WrongAddressedBlock.source WrongAddressedBlock.target [] = false := by decide
theorem wrong_logical_index_changes_execution :
    agree WrongAddressLogical.source WrongAddressLogical.target [] = false := by decide
theorem wrong_address_family_changes_execution :
    agree WrongAddressFamily.source WrongAddressFamily.target [] = false := by decide
theorem reused_call_bases_preserve_quantum_addresses :
    agree ReusedNestedCallBases.source ReusedNestedCallBases.target nestedVars = true := by decide
theorem reused_call_bases_change_record_provenance :
    targetRecordTrace ReusedNestedCallBases.target nestedVars ≠
      targetRecordTrace NestedLoopCall.target nestedVars := by decide

/-- A source free scalar can be captured by target hidden formals even when its gadget has
no scalar parameters. The namespace gate rejects this source independently of the compiler. -/
private def captureGadget : PPMGadget := {
  name := "capture"
  params := []
  body := .meas (.var "rv_database") (.lit 0) }

private def captureSource : FormalRV.QParamQEC.Syntax.SourceFile := {
  JointZZ.source with
  params := []
  gadgets := [captureGadget]
  progBody := some (.call "capture" [] (.gen (.var FormalRV.Shor.Program.GateLang.idxVar))) }

theorem reserved_free_scalar_rejected :
    FormalRV.Compile.ValidationTraversal.sourceNamespaceValid captureSource = false := by decide
theorem source_call_keeps_ambient_scalar :
    (({ env := [("rv_database", 7)] } : I.Context).called captureGadget []
      (.gen (.var FormalRV.Shor.Program.GateLang.idxVar))).index (.var "rv_database") = 7 := by decide
theorem target_call_shadows_hidden_scalar :
    (T.called ParametricLoopCall.target.gadgets
      { environment := { vars := [("rv_database", 7)] } } "resetWire"
      [.lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0, .lit 0,
       .var "LogicData", .var "LogicalAncilla"]).map
        (fun result => result.1.environment.eval (.var "rv_database")) = .ok 0 := by decide

/-- This matcher uses the independently expanded actions, including record provenance and
the complete local protocol check. Whole-file resource validation is a separate companion. -/
private def matched (source : FormalRV.QParamQEC.Syntax.SourceFile) (target : File)
    (vars : List (String × Nat)) : Bool :=
  match target.codes, targetActions target vars with
  | code :: _, .ok instructions =>
      FormalRV.Compile.ExecutionMatch.check code target.mergedDecls {} {}
        (sourceActions source vars) instructions
  | _, _ => false

theorem direct_loop_fully_matched :
    matched DirectLoop.source DirectLoop.target loopVars = true := by decide

theorem retained_loop_call_fully_matched :
    matched ParametricLoopCall.source ParametricLoopCall.target loopVars = true := by decide

theorem nested_loop_call_fully_matched :
    matched NestedLoopCall.source NestedLoopCall.target nestedVars = true := by decide

theorem distinct_source_records_fully_matched :
    matched SourceRegisters.source SourceRegisters.target [] = true := by decide

theorem overwritten_source_record_fully_matched :
    matched TwoAdaptiveUnits.source TwoAdaptiveUnits.target [] = true := by decide

theorem materialized_inverse_fully_matched :
    matched MaterializedReverseCall.source MaterializedReverseCall.target [] = true := by decide

theorem steane_multiblock_fully_matched :
    matched SteaneTwoBlockY.source SteaneTwoBlockY.target [] = true := by decide

theorem lp2_multiblock_fully_matched :
    matched LP2ThreeLogicalProduct.source LP2ThreeLogicalProduct.target [] = true := by decide

theorem malformed_protocols_refused :
    [matched MissingPlus.source MissingPlus.target [],
     matched WrongPlusBand.source WrongPlusBand.target [],
     matched WrongMergeAxis.source WrongMergeAxis.target [],
     matched WrongSplitName.source WrongSplitName.target [],
     matched WrongSplitYield.source WrongSplitYield.target []].all (! ·) = true := by decide

theorem wrong_record_provenance_refused :
    [matched WrongLastPair.source WrongLastPair.target [],
     matched WrongSecondSelector.source WrongSecondSelector.target [],
     matched ReusedAdaptiveBands.source ReusedAdaptiveBands.target [],
     matched ReusedNestedCallBases.source ReusedNestedCallBases.target nestedVars].all (! ·) =
      true := by decide

theorem incorrect_expanded_call_and_loop_refused :
    [matched LostLoop.source LostLoop.target loopVars,
     matched LostCall.source LostCall.target loopVars,
     matched LostNestedLoop.source LostNestedLoop.target nestedVars,
     matched WrongCallActual.source WrongCallActual.target loopVars,
     matched WrongCallDataBase.source WrongCallDataBase.target loopVars,
     matched WrongCallFamily.source WrongCallFamily.target loopVars,
     matched WrongCallArity.source WrongCallArity.target loopVars,
     matched MissingCallee.source MissingCallee.target loopVars].all (! ·) = true := by decide

theorem incorrect_multiblock_addressing_refused :
    [matched WrongAddressedBlock.source WrongAddressedBlock.target [],
     matched WrongAddressFamily.source WrongAddressFamily.target [],
     matched WrongAddressLogical.source WrongAddressLogical.target []].all (! ·) = true := by decide

theorem preparation_requires_separate_contract :
    [matched TInjection.source TInjection.target [],
     matched EncodedY.source EncodedY.target [],
     matched CCZPort.source CCZPort.target []].all (! ·) = true := by decide

theorem extra_target_suffix_refused :
    matched JointZZ.source
      { JointZZ.target with body := .seq JointZZ.target.body (.stmt (.frame [])) } [] = false :=
  by decide

#verify_clean direct_loop_source_order
#verify_clean direct_loop_target_order
#verify_clean retained_call_source_order
#verify_clean retained_call_target_order
#verify_clean nested_call_source_order
#verify_clean nested_call_target_order
#verify_clean nested_source_record_order
#verify_clean nested_target_record_order
#verify_clean call_source_registers_distinct
#verify_clean call_target_register_provenance
#verify_clean repeated_calls_agree
#verify_clean materialized_inverse_dispatch_agrees
#verify_clean steane_addressed_product_agrees
#verify_clean lp2_addressed_product_agrees
#verify_clean wrong_call_actual_changes_execution
#verify_clean wrong_data_base_changes_execution
#verify_clean wrong_family_is_not_data_execution
#verify_clean missing_nested_loop_changes_execution
#verify_clean wrong_block_changes_execution
#verify_clean wrong_logical_index_changes_execution
#verify_clean wrong_address_family_changes_execution
#verify_clean reused_call_bases_preserve_quantum_addresses
#verify_clean reused_call_bases_change_record_provenance
#verify_clean reserved_free_scalar_rejected
#verify_clean source_call_keeps_ambient_scalar
#verify_clean target_call_shadows_hidden_scalar
#verify_clean direct_loop_fully_matched
#verify_clean retained_loop_call_fully_matched
#verify_clean nested_loop_call_fully_matched
#verify_clean distinct_source_records_fully_matched
#verify_clean overwritten_source_record_fully_matched
#verify_clean materialized_inverse_fully_matched
#verify_clean steane_multiblock_fully_matched
#verify_clean lp2_multiblock_fully_matched
#verify_clean malformed_protocols_refused
#verify_clean wrong_record_provenance_refused
#verify_clean incorrect_expanded_call_and_loop_refused
#verify_clean incorrect_multiblock_addressing_refused
#verify_clean preparation_requires_separate_contract
#verify_clean extra_target_suffix_refused

end FormalRV.CompilerExportTests.ExecutionExpansionControls
