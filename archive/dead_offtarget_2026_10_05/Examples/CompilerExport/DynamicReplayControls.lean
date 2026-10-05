import FormalRV.Compile.Execution.DynamicReplaySimulation
import FormalRV.Compile.Register.SignedDelivery
import FormalRV.Examples.CompilerExport.DynamicPreparationControls
import FormalRV.Examples.CompilerExport.LogicalEncoderCoverageControls

/-! Generated replay updates source indices instead of assuming ancilla[0] and c[0].
Both measured outcomes are executed, and three CCZ ports remain a single preparation action. -/
namespace FormalRV.CompilerArtifactTests.DynamicReplayControls

open FormalRV.QParamPPM FormalRV.Compile
open GuardedOverwriteModel

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_accepted :
    (DynamicReplayProducer.certifyAll code GuardedOverwrite.target.mergedDecls [c0]
      DynamicPreparationControls.source tree).isSome = true := by decide +kernel

def actual := (DynamicReplayProducer.certifyAll code GuardedOverwrite.target.mergedDecls [c0]
  DynamicPreparationControls.source tree).get actual_accepted

def bitsLeaf : TargetExecution.Action → TargetExecution.Step Unit
  | .measurement env protocol, state =>
      [state.write (ExecutionMatch.finalPair env protocol) false,
        state.write (ExecutionMatch.finalPair env protocol) true]
  | _, state => [state]

def initial : GuardedObservation.State Unit := ⟨c0, ⟨(), fun _ ↦ false⟩⟩

theorem actual_runtime_ports :
    (actual.plan.run bitsLeaf initial).map (fun state ↦
      (state.cursor.reserved, state.cursor.addressing.ancilla 0, state.physical.outcomes (0, 2))) =
      [(2, some ("LogicalAncilla", 0, 0), false),
        (2, some ("LogicalAncilla", 1, 0), true)] := by decide +kernel

theorem actual_physical_erasure :
    (actual.plan.run bitsLeaf initial).map GuardedObservation.State.physical =
      GuardedTargetExecution.run bitsLeaf tree initial.physical := actual.erases bitsLeaf initial

def renamedSource : SourceExecution.Action :=
  .seq (.leaf ctx (.prepMagic .tState (.lit 5)))
    (.seq (.leaf ctx (.measP [⟨.lit 5, .z, .anc⟩] ⟨.lit 7, .c⟩))
      (.seq (.guard ctx ⟨.lit 7, .c⟩ (.leaf ctx (.prepMagic .yState (.lit 5))))
        (.leaf ctx (.prepMagic .cczState (.lit 9)))))

def renamedTarget : GuardedTargetExecution.Action :=
  .seq tree (.atom (.preparation .cczState "LogicalAncilla" (2, 5)))

theorem renamed_accepted :
    (DynamicReplayProducer.certifyAll code GuardedOverwrite.target.mergedDecls [c0]
      renamedSource renamedTarget).isSome = true := by decide +kernel

def renamed := (DynamicReplayProducer.certifyAll code GuardedOverwrite.target.mergedDecls [c0]
  renamedSource renamedTarget).get renamed_accepted

theorem renamed_runtime_ports :
    (renamed.plan.run bitsLeaf initial).map (fun state ↦
      (state.cursor.reserved, state.cursor.addressing.ancilla 5)) =
      [(5, some ("LogicalAncilla", 0, 0)),
        (5, some ("LogicalAncilla", 1, 0))] := by decide +kernel

theorem renamed_latest_records :
    (renamed.plan.run bitsLeaf initial).all (fun state ↦
      state.cursor.records.lookup .c 7 == some (0, 2) &&
      state.cursor.records.lookup .c 0 == none) = true := by decide +kernel

theorem ccz_three_ports :
    (renamed.plan.run bitsLeaf initial).all (fun state ↦
      state.cursor.addressing.ancilla 9 == some ("LogicalAncilla", 2, 0) &&
      state.cursor.addressing.ancilla 10 == some ("LogicalAncilla", 3, 0) &&
      state.cursor.addressing.ancilla 11 == some ("LogicalAncilla", 4, 0)) = true := by
  decide +kernel

theorem renamed_static_boundary : ∀ state ∈ renamed.plan.run bitsLeaf initial,
    state.cursor.reserved = 5 := renamed.reservations bitsLeaf initial rfl

theorem extra_target_refused :
    (DynamicReplayProducer.certifyAll code [] [c2] DynamicPreparationControls.guardSource
      (.seq DynamicPreparationControls.guardTarget (.atom (.frame [])))).isSome = false := by
  decide +kernel

theorem stale_selector_refused :
    (DynamicReplayProducer.certifyAll code [] [c2.write true .c 0 (3, 5)]
      DynamicPreparationControls.guardSource
      DynamicPreparationControls.guardTarget).isSome = false := by
  decide +kernel

open LogicalEncoderCoverageControls in
theorem complex_delivery_generated (species : MagicSpecies) :
    (SignedDelivery.generate complexSigned (2 * PreparationExecution.arity species) 0 species
      (0, PreparationExecution.arity species)).isOk = true := by
  apply SignedDelivery.generate_complete _ _ _ _ _ complex_checked complex_consistent complex_rank
  cases species <;> decide +kernel

theorem five_qubit_delivery_generated :
    (SignedDelivery.generate CodeInterpretation.fiveQubit 5 0 .tState (0, 1)).isOk = true :=
  SignedDelivery.generate_complete _ _ _ _ _ CodeInterpretation.five_qubit_checked
    GeneralCodeControls.fiveQubitCertificate.signed_consistent
    GeneralCodeControls.fiveQubitCertificate.rank_correct (by decide +kernel)

#verify_clean actual_accepted
#verify_clean actual_runtime_ports
#verify_clean actual_physical_erasure
#verify_clean renamed_accepted
#verify_clean renamed_runtime_ports
#verify_clean renamed_latest_records
#verify_clean ccz_three_ports
#verify_clean renamed_static_boundary
#verify_clean extra_target_refused
#verify_clean stale_selector_refused
#verify_clean complex_delivery_generated
#verify_clean five_qubit_delivery_generated

end FormalRV.CompilerArtifactTests.DynamicReplayControls
