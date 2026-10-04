import FormalRV.Examples.ScalableResourceBounds.LoopedPrivatePorts
import FormalRV.QParamSpecSys.CallMemory.ClosedCallerAssembly

/-! Compare the general closed-frame execution with the complete parsed loop example. The
resource result must match canonical caller execution; a private/data alias is refused. -/
namespace FormalRV.Examples.ScalableResourceBounds.ClosedCallerAssemblyControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open LoopedPrivatePorts
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

def summary := SourceServices.memorySummary storage
  (CallContractAssembly.LocalProof.ofStorage storage).memory
def inputs := VerifiedResources.dataInputs 3

theorem scope : CallMemoryClosedFamily.Scope inputs summary := by
  apply ClosedCallerAssembly.full_scope (VerifiedResources.dataInputs_unique 3)
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def result := CallMemoryClosedFamily.returned (CallMemory.initial inputs) summary

theorem roundtrip : CallMemory.run timing program.env [.enter 0 summary, .leave 0 summary]
    (CallMemory.initial inputs) = some result :=
  CallMemoryClosedFamily.roundtrip timing program.env 0
    (CallMemoryClosedFamily.initial_closed inputs 4 (by decide +kernel)) scope (by decide +kernel)

theorem matches_complete_source : result = admission.memory.final := by decide +kernel

theorem private_data_alias_refused :
    ¬ CallMemoryClosedFamily.Scope inputs {summary with privateKeys := [(Reg.data, 0)]} := by
  intro alleged
  exact alleged.privateApart (.data, 0) (by simp) (by decide +kernel)

#verify_clean scope
#verify_clean roundtrip
#verify_clean matches_complete_source
#verify_clean private_data_alias_refused
end FormalRV.Examples.ScalableResourceBounds.ClosedCallerAssemblyControls
