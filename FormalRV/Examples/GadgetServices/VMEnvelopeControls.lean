import FormalRV.Examples.GadgetServices.Proofs
import FormalRV.Examples.GadgetServices.ServiceAdmissionControls

/-! Physical windows alone miss occupied call spans. The final VM bundle must reject those
counterexamples, even though the same primitive allocation/protocol checker succeeds.
-/
namespace FormalRV.Examples.GadgetServices.VMEnvelopeControls
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamSys.Parser
open ServiceAdmissionControls
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def accepted (m : MachineContract.Supply) (file : SysFile) (deadline : Nat) : Bool :=
  (VMResources.SourceObligations.certify 64 timing m [] fields file deadline).isSome

theorem opaque_service_shortage_refused :
    MachineContract.check timing original.env oneSlot 2 raw extra = true ∧
      accepted oneSlot original 1500 = false := by decide +kernel

theorem declared_machine_accepted : accepted supply original 1500 = true := by decide +kernel

theorem primitive_finish_is_not_call_return :
    TextResourceAudit.completionNs timing original.env raw = 600 ∧
      accepted supply original 600 = false := by decide +kernel

def sharedData : SysFile := {original with
  body := .seq (.call "pulse" [.lit 0] ⟨.lit 0, .ns⟩)
    (.call "pulse" [.lit 0] ⟨.lit 500, .ns⟩)}

def sharedOps := (Materialize.materialize 64 sharedData.witness sharedData.gadgets
  sharedData.body).get (by decide +kernel)

theorem disjoint_internal_times_do_not_allow_shared_call_data :
    (VerifiedResources.certify timing sharedData.env supply [] 2
      (Materialize.asProgram sharedOps)).isSome = true ∧
      accepted supply sharedData 1500 = false := by decide +kernel

theorem bundled_qubit_bound :
    max disjoint.vm_certificate.physical.execution.region.ledger.peak
      disjoint.vm_certificate.source.services.memory.final.peak ≤ 2 :=
  disjoint.vm_certificate.qubits

theorem bundled_return_bound (finish : Nat)
    (event : SourceCompletion.Event disjoint.timing disjoint.program.gadgets
      disjoint.program.witness [] 0 disjoint.program.body finish) : finish ≤ 1500 :=
  disjoint.vm_certificate.source.call_returns event

#verify_clean opaque_service_shortage_refused
#verify_clean declared_machine_accepted
#verify_clean primitive_finish_is_not_call_return
#verify_clean disjoint_internal_times_do_not_allow_shared_call_data
#verify_clean bundled_qubit_bound
#verify_clean bundled_return_bound
end FormalRV.Examples.GadgetServices.VMEnvelopeControls
