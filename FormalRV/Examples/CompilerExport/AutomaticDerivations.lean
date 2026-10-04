import FormalRV.Compile.FileCertificate.ConstructedTraversal
import FormalRV.Examples.CompilerExport.AllFixtures
import FormalRV.Examples.CompilerExport.ParametricFixtures
import FormalRV.Examples.CompilerExport.GuardCompositionFixtures
import FormalRV.Examples.CompilerExport.CallReturnFixture

/-! Kernel evaluation of automatic source/target derivation construction on actual OCaml
exports. These finite regressions provide no hand-written trees, cursor paths, callee histories
or syntax derivations. They do not prove universal acceptance of OCaml lowering. -/
namespace FormalRV.CompilerExportTests.AutomaticDerivations

open FormalRV.Compile
open TranslationValidation (Environment)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def environment : Environment := { vars := [("n", 3), ("m", 2), ("e", 3), ("i", 0)] }

theorem JointZZ_constructed :
    (ConstructedTraversal.certify JointZZ.source JointZZ.target environment 8 128).isSome =
      true := by decide +kernel

theorem OrdinaryMeas_constructed :
    (ConstructedTraversal.certify OrdinaryMeas.source OrdinaryMeas.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem MixedXYZ_constructed :
    (ConstructedTraversal.certify MixedXYZ.source MixedXYZ.target environment 8 128).isSome =
      true := by decide +kernel

theorem DuplicateIdentity_constructed :
    (ConstructedTraversal.certify DuplicateIdentity.source DuplicateIdentity.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem TwoSurgeries_constructed :
    (ConstructedTraversal.certify TwoSurgeries.source TwoSurgeries.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ParametricLoopCall_constructed :
    (ConstructedTraversal.certify ParametricLoopCall.source ParametricLoopCall.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem DirectLoop_constructed :
    (ConstructedTraversal.certify DirectLoop.source DirectLoop.target environment 8 128).isSome =
      true := by decide +kernel

theorem DescendingLoop_constructed :
    (ConstructedTraversal.certify DescendingLoop.source DescendingLoop.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ParameterBranch_constructed :
    (ConstructedTraversal.certify ParameterBranch.source ParameterBranch.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ConstantTrueBranch_constructed :
    (ConstructedTraversal.certify ConstantTrueBranch.source ConstantTrueBranch.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ConstantFalseBranch_constructed :
    (ConstructedTraversal.certify ConstantFalseBranch.source ConstantFalseBranch.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem TwoAdaptiveUnits_constructed :
    (ConstructedTraversal.certify TwoAdaptiveUnits.source TwoAdaptiveUnits.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem TwoCalls_constructed :
    (ConstructedTraversal.certify TwoCalls.source TwoCalls.target environment 8 128).isSome =
      true := by decide +kernel

theorem MaterializedReverseCall_constructed :
    (ConstructedTraversal.certify MaterializedReverseCall.source MaterializedReverseCall.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem NestedLoopCall_constructed :
    (ConstructedTraversal.certify NestedLoopCall.source NestedLoopCall.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem SourceRegisters_constructed :
    (ConstructedTraversal.certify SourceRegisters.source SourceRegisters.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem TInjection_constructed :
    (ConstructedTraversal.certify TInjection.source TInjection.target environment 8 128).isSome =
      true := by decide +kernel

theorem TdgInjection_constructed :
    (ConstructedTraversal.certify TdgInjection.source TdgInjection.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem EncodedY_constructed :
    (ConstructedTraversal.certify EncodedY.source EncodedY.target environment 8 128).isSome =
      true := by decide +kernel

theorem MagicPort_constructed :
    (ConstructedTraversal.certify MagicPort.source MagicPort.target environment 8 128).isSome =
      true := by decide +kernel

theorem LP2SameBlock_constructed :
    (ConstructedTraversal.certify LP2SameBlock.source LP2SameBlock.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem CCZPort_constructed :
    (ConstructedTraversal.certify CCZPort.source CCZPort.target environment 8 128).isSome =
      true := by decide +kernel

theorem SteaneTwoBlockY_constructed :
    (ConstructedTraversal.certify SteaneTwoBlockY.source SteaneTwoBlockY.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem LP2ThreeLogicalProduct_constructed :
    (ConstructedTraversal.certify LP2ThreeLogicalProduct.source LP2ThreeLogicalProduct.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem SymbolicRotation_constructed :
    (ConstructedTraversal.certify SymbolicRotation.source SymbolicRotation.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ParsedMemory_constructed :
    (ConstructedTraversal.certify ParsedMemory.source ParsedMemory.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ParsedMeasurement_constructed :
    (ConstructedTraversal.certify ParsedMeasurement.source ParsedMeasurement.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem ParsedLoop_constructed :
    (ConstructedTraversal.certify ParsedLoop.source ParsedLoop.target environment 8 128).isSome =
      true := by decide +kernel

theorem MissingPlus_refused :
    (ConstructedTraversal.certify MissingPlus.source MissingPlus.target environment 8 128).isSome =
      false := by decide +kernel

theorem WrongPlusBand_refused :
    (ConstructedTraversal.certify WrongPlusBand.source WrongPlusBand.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongLastPair_refused :
    (ConstructedTraversal.certify WrongLastPair.source WrongLastPair.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongMergeAxis_refused :
    (ConstructedTraversal.certify WrongMergeAxis.source WrongMergeAxis.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongConditionalFrame_refused :
    (ConstructedTraversal.certify WrongConditionalFrame.source WrongConditionalFrame.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongSplitName_refused :
    (ConstructedTraversal.certify WrongSplitName.source WrongSplitName.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongSplitYield_refused :
    (ConstructedTraversal.certify WrongSplitYield.source WrongSplitYield.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem LostLoop_refused :
    (ConstructedTraversal.certify LostLoop.source LostLoop.target environment 8 128).isSome =
      false := by decide +kernel

theorem AscendingDescendingLoop_refused :
    (ConstructedTraversal.certify AscendingDescendingLoop.source AscendingDescendingLoop.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem DoubledDescendingLoop_refused :
    (ConstructedTraversal.certify DoubledDescendingLoop.source DoubledDescendingLoop.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongParameterArm_refused :
    (ConstructedTraversal.certify WrongParameterArm.source WrongParameterArm.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem LostCall_refused :
    (ConstructedTraversal.certify LostCall.source LostCall.target environment 8 128).isSome =
      false := by decide +kernel

theorem WrongCallActual_refused :
    (ConstructedTraversal.certify WrongCallActual.source WrongCallActual.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongCallDataBase_refused :
    (ConstructedTraversal.certify WrongCallDataBase.source WrongCallDataBase.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongCallFamily_refused :
    (ConstructedTraversal.certify WrongCallFamily.source WrongCallFamily.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongCallArity_refused :
    (ConstructedTraversal.certify WrongCallArity.source WrongCallArity.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem MissingCallee_refused :
    (ConstructedTraversal.certify MissingCallee.source MissingCallee.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongSecondSelector_refused :
    (ConstructedTraversal.certify WrongSecondSelector.source WrongSecondSelector.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem LostNestedLoop_refused :
    (ConstructedTraversal.certify LostNestedLoop.source LostNestedLoop.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem WrongMagicDestination_refused :
    (ConstructedTraversal.certify WrongMagicDestination.source WrongMagicDestination.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem MissingEncodedY_refused :
    (ConstructedTraversal.certify MissingEncodedY.source MissingEncodedY.target
      environment 8 128).isSome =
      false := by decide +kernel

theorem nested_guards_constructed :
    (ConstructedTraversal.certify GuardComposition.Nested.source GuardComposition.Nested.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem guarded_loop_constructed :
    (ConstructedTraversal.certify GuardComposition.Loop.source GuardComposition.Loop.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem empty_guard_constructed :
    (ConstructedTraversal.certify GuardComposition.Empty.source GuardComposition.Empty.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem nested_call_return_constructed :
    (ConstructedTraversal.certify CallReturnFixture.source CallReturnFixture.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem continuation_constructed :
    (ConstructedTraversal.certify
      ParametricRotationContinuation.source ParametricRotationContinuation.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem rotation_nested_constructed :
    (ConstructedTraversal.certify ParametricRotationNested.source ParametricRotationNested.target
      environment 8 128).isSome =
      true := by decide +kernel

theorem zero_loop_constructed :
    (ConstructedTraversal.certify DirectLoop.source DirectLoop.target
      { vars := [("n", 0)] } 8 128).isSome = true := by decide +kernel

#verify_clean JointZZ_constructed
#verify_clean OrdinaryMeas_constructed
#verify_clean MixedXYZ_constructed
#verify_clean DuplicateIdentity_constructed
#verify_clean TwoSurgeries_constructed
#verify_clean ParametricLoopCall_constructed
#verify_clean DirectLoop_constructed
#verify_clean DescendingLoop_constructed
#verify_clean ParameterBranch_constructed
#verify_clean ConstantTrueBranch_constructed
#verify_clean ConstantFalseBranch_constructed
#verify_clean TwoAdaptiveUnits_constructed
#verify_clean TwoCalls_constructed
#verify_clean MaterializedReverseCall_constructed
#verify_clean NestedLoopCall_constructed
#verify_clean SourceRegisters_constructed
#verify_clean TInjection_constructed
#verify_clean TdgInjection_constructed
#verify_clean EncodedY_constructed
#verify_clean MagicPort_constructed
#verify_clean LP2SameBlock_constructed
#verify_clean CCZPort_constructed
#verify_clean SteaneTwoBlockY_constructed
#verify_clean LP2ThreeLogicalProduct_constructed
#verify_clean SymbolicRotation_constructed
#verify_clean ParsedMemory_constructed
#verify_clean ParsedMeasurement_constructed
#verify_clean ParsedLoop_constructed
#verify_clean MissingPlus_refused
#verify_clean WrongPlusBand_refused
#verify_clean WrongLastPair_refused
#verify_clean WrongMergeAxis_refused
#verify_clean WrongConditionalFrame_refused
#verify_clean WrongSplitName_refused
#verify_clean WrongSplitYield_refused
#verify_clean LostLoop_refused
#verify_clean AscendingDescendingLoop_refused
#verify_clean DoubledDescendingLoop_refused
#verify_clean WrongParameterArm_refused
#verify_clean LostCall_refused
#verify_clean WrongCallActual_refused
#verify_clean WrongCallDataBase_refused
#verify_clean WrongCallFamily_refused
#verify_clean WrongCallArity_refused
#verify_clean MissingCallee_refused
#verify_clean WrongSecondSelector_refused
#verify_clean LostNestedLoop_refused
#verify_clean WrongMagicDestination_refused
#verify_clean MissingEncodedY_refused
#verify_clean nested_guards_constructed
#verify_clean guarded_loop_constructed
#verify_clean empty_guard_constructed
#verify_clean nested_call_return_constructed
#verify_clean continuation_constructed
#verify_clean rotation_nested_constructed
#verify_clean zero_loop_constructed

end FormalRV.CompilerExportTests.AutomaticDerivations

