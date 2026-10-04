import FormalRV.Examples.GE2021Readout.ReadoutFile
import FormalRV.Examples.GE2021Readout.ReadoutCallNames
import FormalRV.Examples.GE2021Readout.ExtractionCompletion
import FormalRV.QParamSpecSys.SourceAssembly.SourceCompletionTransport
import FormalRV.QParamSpecSys.SourceChecks.ProgramCompletion

/-! The readout's complete source-return certificate uses the saved extraction contract.
No loop is enumerated and no callee execution or completion checker is rerun. -/
namespace FormalRV.Examples.GE2021Readout.ReadoutReturns
open FormalRV.System.SysProg QParamSpecSys Materialize SourceCompletion
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem call_names : LocalCallCompletion.usesOnly (fun name ↦ name == "surfaceRound")
    Input.readout.body = true := ReadoutCallNames.allowed

def bodyFuel := Input.readout.body.nodes + ExtractionCompletion.depth + 1

theorem body : check Input.timing Input.program.gadgets Input.program.witness
    Input.programFields bodyFuel ReadoutAssembly.locals ["readout"] 0 Input.readout.body
      107127345 = true := by
  apply LocalCallCompletion.assemble (ExtractionCompletion.family Input.program.witness)
    (ReadoutAssembly.source _ ReadoutAssembly.locals 0 ["readout"] (by rfl)
      ReadoutAssembly.root_scope) call_names 107127345
  · intro op member
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp ReadoutFile.physical_bounds.2.2 _
      (List.mem_map.mpr ⟨op, member, rfl⟩)
  · unfold bodyFuel
    exact Nat.lt_add_one (Input.readout.body.nodes + ExtractionCompletion.depth)

def certificate : SourceCompletion.Certificate Input.timing Input.programFields Input.program
    116787945 where
  fuel := bodyFuel + 1
  accepted := by
    change check _ _ _ _ _ _ _ _
      (.call "readout" ReadoutAssembly.arguments ⟨.lit 0, .ns⟩) _ = true
    apply CompletionAssembly.call (gadget := Input.readout) (budget := Input.budget)
    · rfl
    · rfl
    · decide +kernel
    · decide +kernel
    · exact SourceCompletionTransport.deadline_mono body (by decide +kernel)

def authored : SourceCompletion.Certificate Input.timing Input.programFields Input.program
    Input.budget.runtimeNs where
  fuel := certificate.fuel
  accepted := SourceCompletionTransport.deadline_mono certificate.accepted (by decide +kernel)

theorem all_returns {finish : Nat}
    (event : Event Input.timing Input.program.gadgets Input.program.witness [] 0
      Input.program.body finish) : finish ≤ 116787945 := certificate.all_events_finish event

/-- This includes the root's unused final reservation, not just physical completion. -/
theorem root_return : Event Input.timing Input.program.gadgets Input.program.witness [] 0
    Input.program.body 116787945 := by
  exact Event.callReturn (gadget := Input.readout) (by rfl)

/-- Tightness for this printed schedule; the scheduling-independent floor is in ReadoutFile. -/
theorem deadline_minimum {deadline : Nat}
    (accepted : SourceCompletion.Certificate Input.timing Input.programFields Input.program
      deadline) : 116787945 ≤ deadline := accepted.all_events_finish root_return

theorem physical_deadline_insufficient : ¬ Nonempty
    (SourceCompletion.Certificate Input.timing Input.programFields Input.program 107127345) := by
  rintro ⟨accepted⟩
  have bound := deadline_minimum accepted
  omega

theorem upper : ReadoutFile.certificate.execution.region.ledger.peak ≤ Input.budget.qubits ∧
    ReadoutFile.certificate.execution.region.ledger.peak ≤ Input.supply.qubits ∧
    ∀ finish, Event Input.timing Input.program.gadgets Input.program.witness [] 0
      Input.program.body finish → finish ≤ Input.budget.runtimeNs :=
  ProgramCompletion.upper_bounds ReadoutFile.certificate authored

#verify_clean call_names
#verify_clean body
#verify_clean certificate
#verify_clean authored
#verify_clean all_returns
#verify_clean root_return
#verify_clean deadline_minimum
#verify_clean physical_deadline_insufficient
#verify_clean upper
end FormalRV.Examples.GE2021Readout.ReadoutReturns
