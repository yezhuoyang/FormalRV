import FormalRV.Examples.EncoderPhase.ResetCoverageControls
import FormalRV.Compile.System.Physical.SystemPreparationFrame
import FormalRV.Compile.System.Physical.SystemChannelFrameLayout
import FormalRV.Compile.Preparation.PreparedHelperTrace
import FormalRV.QParamSpecSys.Services.CallServiceContract

/-! A resource-admitted real call retains two caller data qubits. The preparation-prefix
contract is proved on arbitrary entangled caller matrices and under arbitrary coordinate charts.
The quantum conclusion concerns this live prefix, not yet the entire framed readout continuation. -/
namespace FormalRV.Examples.EncoderPhase.BorrowedCaller

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open PreparationExecution PhysicalExecution ObservedPreparationExecution
open SystemInstrument SystemInstrumentQuantum SystemInstrumentTransport
open SystemPhysicalInstrument
open scoped Kronecker

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/borrowed_caller.sysprog"

set_option autoImplicit false

def env := program.env

theorem resources : TextResourceAudit.ScheduledMatches certificate 5 3300 := by decide +kernel

theorem actual_call : program.body = .call "preparePhase" [] ⟨.lit 0, .ns⟩ := by
  decide +kernel

theorem body_matches :
    (program.gadgets.get ⟨0, by decide +kernel⟩).body = InterleavedAllocation.program.body := by
  decide +kernel

theorem expansion_matches : ops = InterleavedAllocation.ops := by decide +kernel

def callCertificate := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "preparePhase" [] ⟨.lit 0, .ns⟩).get (by decide +kernel)

theorem call_source : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "preparePhase" [] ⟨.lit 0, .ns⟩) callCertificate.ops := callCertificate.source

theorem call_service_bound (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight timing (Materialize.envOf program.witness) axis
      (extra := VerifiedResources.factoryDemand factories))
      (MachineContract.traceWindows timing (Materialize.envOf program.witness) callCertificate.ops)
      time ≤ callCertificate.services.group.reservation.load axis time :=
  callCertificate.service_bound axis time

def checked := (SystemInitializedPlan.readMixed env block ops).get (by decide +kernel)

theorem density_matches : SystemInterleavedPlan.density checked.val = LivePreparation.density := by
  exact InterleavedAllocation.density_matches

noncomputable def localChannel := SystemPhysicalKraus.preparation
  checked.val.view.prepared checked.val.view.operator

theorem live_execution (calls : Calls (Matrix (Fin 8) (Fin 8) ℂ)) (offset : Nat)
    (state : DensityState (Fin 8)) :
    run (leaf block) calls env offset (Materialize.asProgram checked.val.live) state =
      channel localChannel.run state :=
  SystemPreparationFrame.mixed_run checked.val calls offset state

theorem local_contract (ρ : Matrix (Fin 8) (Fin 8) ℂ) :
    localChannel.run ρ = trace ρ • LivePreparation.density := by
  have h := SystemPhysicalKraus.prepared checked.val.view.prepared checked.val.view.operator
    checked.property ρ
  change localChannel.run ρ = trace ρ • SystemInterleavedPlan.density checked.val at h
  rwa [density_matches] at h

theorem entangled_caller {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : Matrix (S × Fin 8) (S × Fin 8) ℂ) :
    (SystemChannelFrame.frame localChannel).run ρ =
      partialTrace ρ ⊗ₖ LivePreparation.density := by
  rw [SystemChannelFrame.frame_run]
  exact SystemChannelFrame.replacement _ _ local_contract ρ

theorem caller_preserved {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : Matrix (S × Fin 8) (S × Fin 8) ℂ) :
    partialTrace ((SystemChannelFrame.frame localChannel).run ρ) = partialTrace ρ := by
  rw [entangled_caller, PreparedHelperTrace.tensor_trace, LivePreparation.normalized.1, one_smul]

theorem placed_caller {S P : Type*} [Fintype S] [DecidableEq S] [Fintype P]
    (chart : P ≃ S × Fin 8) (ρ : Matrix P P ℂ) :
    (SystemChannelFrameLayout.atLayout localChannel chart).run ρ =
      (partialTrace (ρ.submatrix chart.symm chart.symm) ⊗ₖ LivePreparation.density).submatrix
        chart chart := SystemChannelFrameLayout.replacement _ _ _ local_contract ρ

#verify_clean resources
#verify_clean actual_call
#verify_clean body_matches
#verify_clean expansion_matches
#verify_clean call_source
#verify_clean call_service_bound
#verify_clean density_matches
#verify_clean live_execution
#verify_clean local_contract
#verify_clean entangled_caller
#verify_clean caller_preserved
#verify_clean placed_caller

end FormalRV.Examples.EncoderPhase.BorrowedCaller
