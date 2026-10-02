import FormalRV.Examples.GE2021Readout.CallerMemorySource

/-! Canonical opaque reservation memory for the complete compiled small-readout body.
Three caller positions compose from one local phase rule; all 243 extraction bodies remain
behind their saved contracts. This certificate does not yet seal aggregate source services. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutReservedMemory
open FormalRV.System.SysProg QParamSpecSys
open CallMemoryPortTransport PrimitiveCallMemoryPorts CallMemoryRuleAssembly
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem next_epoch (i : Nat) : ReadoutServices.epoch (i+1) =
    ReadoutServices.epoch i+38929315 := Nat.succ_mul i 38929315

theorem final_epoch : ReadoutServices.epoch 3 = 116787945 := by decide

theorem body_rule : Rule Input.timing Input.program.env
    (CallMemory.events Input.program.env ReadoutSourceLayout.root.actions)
    CallerPrefixInstances.resident CallerPrefixInstances.resident 0 116787945 2871 := by
  rw [CallerMemorySource.root]
  have combined := CallMemoryRuleAssembly.iterations CallerMemoryExecution.actions
    (fun _ ↦ CallerPrefixInstances.resident) ReadoutServices.epoch 2871 3
    (fun _ _ order ↦ Nat.mul_le_mul_right 38929315 order)
    (by intro i _; simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs])
    (by
      intro i legal
      rw [next_epoch]
      exact CallerMemoryExecution.from_caller i legal)
  rw [final_epoch] at combined
  exact combined

theorem execution : ∃ after, CallMemory.run Input.timing Input.program.env
    (CallMemory.events Input.program.env ReadoutSourceLayout.root.actions)
    (CallMemory.initial CallerPrefixInstances.resident) = some after ∧
    Boundary CallerPrefixInstances.resident 116787945 2871 after ∧ Coherent after :=
  body_rule _ (Boundary.of_closed (CallMemoryClosedFamily.initial_closed _ _
    (by simp [CallerPrefixInstances.resident, VerifiedResources.dataInputs])))
    (PrimitiveCallMemoryPorts.initial _)

noncomputable def certificate : CallMemory.Certificate Input.timing Input.program.env
    ReadoutSourceLayout.root.actions CallerPrefixInstances.resident where
  final := execution.choose
  executed := execution.choose_spec.1
  uniqueInputs := VerifiedResources.dataInputs_unique 2187
  closed := execution.choose_spec.2.1.closed.frames

theorem returned : Boundary CallerPrefixInstances.resident 116787945 2871 certificate.final :=
  execution.choose_spec.2.1

theorem bounds : 2187 ≤ certificate.final.peak ∧ certificate.final.peak ≤ 2871 :=
  ⟨CallMemory.run_peak_mono certificate.executed, returned.closed.peak⟩

theorem no_ancillas : VerifiedResources.closed certificate.final.outside = true := by
  apply ReadyReleaseExecution.closed returned.ports
  intro key member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  rfl

theorem canonical_checker : CallMemory.certify Input.timing Input.program.env
    ReadoutSourceLayout.root.actions CallerPrefixInstances.resident = some certificate :=
  CallMemory.certify_eq certificate

#verify_clean next_epoch
#verify_clean final_epoch
#verify_clean body_rule
#verify_clean execution
#verify_clean certificate
#verify_clean returned
#verify_clean bounds
#verify_clean no_ancillas
#verify_clean canonical_checker
end FormalRV.Examples.GE2021Readout.ReadoutReservedMemory
