import FormalRV.Examples.GE2021PreparationShared.WholeSource
import FormalRV.Examples.GE2021PreparationShared.EncoderBoundary

/-! Full preparation ownership from an empty machine allocation to an empty
allocation. Four saved phase rules compose without replaying any implementation. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholeMemory
open FormalRV.System.SysProg QParamSpecSys EncoderInput
open CallMemoryRuleAssembly CallMemoryPortTransport PrimitiveCallMemoryPorts
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

noncomputable def phase (i : Nat) : List CallMemory.Action :=
  if i = 0 then CallMemoryIterations.actions AllocationLoop.actions 92
  else if i = 1 then operations.map CallMemory.Action.primitive
  else if i = 2 then (PreparationMemory.block [] [] (by rfl)).actions
  else if i = 3 then [.primitive FinalRelease.op] else []
def ports (i : Nat) := if i = 0 ∨ 4 ≤ i then [] else PreparationLoopMemory.resident
def time (i : Nat) := if i = 0 then 0 else if i = 1 then 36800 else if i = 2 then 1735720 else 11396320

theorem allocation_actions : CallMemoryIterations.actions AllocationLoop.actions 92 =
    AllocationLoop.operations.map CallMemory.Action.primitive := by
  simp only [CallMemoryIterations.actions, AllocationLoop.operations, List.map_flatMap]
  rfl

theorem local_rule (i : Nat) (legal : i < 4) :
    Rule Input.timing env (CallMemory.events env (phase i))
      (ports i) (ports (i+1)) (time i) (time (i+1)) 1358 := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact AllocationLoop.from_caller
  · exact EncoderBoundary.memory
  · exact PreparationMemory.from_caller [] [] (by rfl)
  · exact FinalRelease.rule

theorem exact_actions : CallMemoryIterations.actions phase 4 = (WholeSource.block [] (by rfl)).actions := by
  rw [WholeSource.exact_actions, ← allocation_actions]
  change _ ++ (_ ++ (_ ++ (_ ++ []))) = _
  simp only [List.append_nil, List.append_assoc]
  rfl

theorem from_caller : Rule Input.timing env
    (CallMemory.events env (WholeSource.block [] (by rfl)).actions) [] [] 0 11396320 1358 := by
  rw [← exact_actions]
  exact CallMemoryRuleAssembly.iterations phase ports time 1358 4
    (by intro i j order; unfold time; split_ifs <;> omega)
    (by intro i _; unfold ports; split_ifs <;> simp [PreparationLoopMemory.resident_count]) local_rule

theorem execution : ∃ after,
    CallMemory.run Input.timing env (CallMemory.events env (WholeSource.block [] (by rfl)).actions)
      (CallMemory.initial []) = some after ∧ Boundary [] 11396320 1358 after ∧ Coherent after :=
  from_caller _ (Boundary.of_closed (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])

noncomputable def certificate : CallMemory.Certificate Input.timing env
    (WholeSource.block [] (by rfl)).actions [] where
  final := execution.choose
  executed := execution.choose_spec.1
  uniqueInputs := by decide
  closed := execution.choose_spec.2.1.closed.frames

theorem returned : certificate.final.outside.live = [] := by
  have size := execution.choose_spec.2.1.ports.length_eq
  simpa only [List.length_map, List.length_nil, List.length_eq_zero_iff] using size

theorem peak : certificate.final.peak ≤ 1358 := execution.choose_spec.2.1.closed.peak

#verify_clean allocation_actions
#verify_clean local_rule
#verify_clean exact_actions
#verify_clean from_caller
#verify_clean execution
#verify_clean certificate
#verify_clean returned
#verify_clean peak
end FormalRV.Examples.GE2021PreparationShared.WholeMemory
