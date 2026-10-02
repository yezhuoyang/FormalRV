import FormalRV.Examples.GE2021PreparationShared.PreparationPhysical
import FormalRV.Examples.GE2021PreparationShared.WholeWitness

/-! Physical execution of the complete standalone preparation. Allocation,
encoding, nested maintenance and release compose through saved ready-port rules.
The primitive converse produces the real lifetime ledger, not an opaque peak. -/
namespace FormalRV.Examples.GE2021PreparationShared.WholePhysical
open FormalRV.System.SysProg QParamSpecSys EncoderInput
open CallMemoryRuleAssembly CallMemoryPortTransport PrimitiveCallMemoryPorts
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

def phase (i : Nat) : List CallMemory.Action :=
  if i = 0 then CallMemoryIterations.actions AllocationLoop.actions 92
  else if i = 1 then operations.map CallMemory.Action.primitive
  else if i = 2 then (PreparationProtocolSource.operations []).map CallMemory.Action.primitive
  else if i = 3 then [.primitive FinalRelease.op] else []

theorem local_rule (i : Nat) (legal : i < 4) :
    Rule Input.timing env (CallMemory.events env (phase i))
      (WholeMemory.ports i) (WholeMemory.ports (i+1))
      (WholeMemory.time i) (WholeMemory.time (i+1)) 1358 := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · dsimp only [phase, WholeMemory.ports, WholeMemory.time]
    exact AllocationLoop.from_caller
  · dsimp only [phase, WholeMemory.ports, WholeMemory.time]
    exact EncoderBoundary.memory
  · dsimp only [phase, WholeMemory.ports, WholeMemory.time]
    exact PreparationPhysical.from_caller []
  · dsimp only [phase, WholeMemory.ports, WholeMemory.time]
    exact FinalRelease.rule

theorem exact_actions : CallMemoryIterations.actions phase 4 =
    WholeSource.operations.map CallMemory.Action.primitive := by
  rw [WholeSource.operations, List.map_append, List.map_append, List.map_append,
    ← WholeMemory.allocation_actions]
  change _ ++ (_ ++ (_ ++ (_ ++ []))) = _
  simp only [List.append_nil, List.append_assoc]
  rfl

theorem from_caller : Rule Input.timing env
    (CallMemory.events env (WholeSource.operations.map CallMemory.Action.primitive))
    [] [] 0 11396320 1358 := by
  have saved := CallMemoryRuleAssembly.iterations phase WholeMemory.ports WholeMemory.time 1358 4
    (by intro i j order; unfold WholeMemory.time; split_ifs <;> omega)
    (by intro i _; unfold WholeMemory.ports; split_ifs <;> simp [PreparationLoopMemory.resident_count])
    local_rule
  exact Eq.mp (congrArg (fun actions ↦ Rule Input.timing env
    (CallMemory.events env actions) [] [] 0 11396320 1358) exact_actions) saved

theorem execution : ∃ after,
    CallMemory.run Input.timing env
      (CallMemory.events env (WholeSource.operations.map CallMemory.Action.primitive))
      (CallMemory.initial []) = some after ∧ Boundary [] 11396320 1358 after ∧ Coherent after :=
  from_caller _ (Boundary.of_closed (CallMemoryClosedFamily.initial_closed [] 1358 (by decide)))
    (PrimitiveCallMemoryPorts.initial [])

noncomputable def primitive : CallMemory.Certificate Input.timing env
    (WholeSource.operations.map CallMemory.Action.primitive) [] where
  final := execution.choose
  executed := execution.choose_spec.1
  uniqueInputs := by decide
  closed := execution.choose_spec.2.1.closed.frames

noncomputable def actual : CallMemory.Certificate Input.timing Input.program.env
    (WholeSource.operations.map CallMemory.Action.primitive) [] :=
  ClosedOperationEnvironment.memory env Input.program.env primitive (by
    simpa only [ClosedOperationEnvironment.actionsClosed, List.all_map] using WholeWitness.closed)

noncomputable def ledger : Lifetimes.Ledger := actual.final.outside

theorem lifetime : Lifetimes.run Input.timing Input.program.env WholeSource.operations
    (Lifetimes.initial []) = some ledger := by
  have saved := PrimitiveCallMemory.to_lifetime actual
  obtain ⟨after, ran, _⟩ := WholeWitness.protocol
  rw [PublicProtocolCoordinates.ordered ran] at saved
  exact saved

theorem peak : ledger.peak ≤ 1358 := execution.choose_spec.2.1.closed.localPeak

theorem returned : ledger.live = [] := by
  have size := execution.choose_spec.2.1.ports.length_eq
  simpa only [List.length_map, List.length_nil, List.length_eq_zero_iff] using size

/-- Every physical prefix is bounded, including busy or idle allocated workspace. -/
theorem prefix_bound (front rest : List SysOp) (middle : Lifetimes.Ledger)
    (partition : WholeSource.operations = front ++ rest)
    (ran : Lifetimes.run Input.timing Input.program.env front (Lifetimes.initial []) = some middle) :
    middle.live.length ≤ 1358 := by
  have full := lifetime
  rw [partition] at full
  exact (Lifetimes.prefix_live_le_final_peak (Lifetimes.initial_live_le_peak []) ran full).trans peak

#verify_clean local_rule
#verify_clean exact_actions
#verify_clean from_caller
#verify_clean execution
#verify_clean primitive
#verify_clean actual
#verify_clean lifetime
#verify_clean peak
#verify_clean returned
#verify_clean prefix_bound
end FormalRV.Examples.GE2021PreparationShared.WholePhysical
