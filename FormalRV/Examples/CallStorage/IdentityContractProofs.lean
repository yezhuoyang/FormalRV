import FormalRV.Examples.CallStorage.Proofs
import FormalRV.QParamSpecSys.SourceAssembly.IdentitySourceSummary
import FormalRV.QParamSpecSys.Services.IdentityServices
import FormalRV.Examples.MixedSystemCalls.IdentityProofs

/-! Rebind the actual magic-producing call from base 0 to base 40. Its local storage and
nested memory proofs are reused; the target text also receives independent full VM admission.
-/
namespace FormalRV.Examples.CallStorage.IdentityContractProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

sys_certify_scheduled_resources from
  "FormalRV/Examples/CallStorage/returned_magic_relocated.sysprog"

def relocation : IdentityTransport.Renaming := .ofIndices
  (fun reg index ↦ index + if reg = .anc then 40 else 0) (fun _ index ↦ index)
  (fun _ _ _ equal ↦ Nat.add_right_cancel equal) (fun _ _ _ equal ↦ equal)

def sourceCall := (CallServiceContract.certify 64 timing
  (VerifiedResources.factoryDemand factories) program.witness [] program.gadgets specFields
  [] 0 "produceMagic" [.lit 40] ⟨.lit 0, .ns⟩).get (by decide +kernel)

theorem actual_call_images :
    List.Forall₂ (IdentityTransport.OpImage relocation returned_magic.program.env program.env)
      returned_magic.sourceCall.ops sourceCall.ops := by decide +kernel

def storage := IdentityTransport.lifetimeContract relocation
  returned_magic.program.env program.env actual_call_images returned_magic.storage

def services := IdentityTransport.group relocation returned_magic.timing returned_magic.factories
  returned_magic.sourceCall.services.group sourceCall.ops actual_call_images

theorem source_bound : Materialize.Expands program.gadgets program.witness [] [] 0
    (.call "produceMagic" [.lit 40] ⟨.lit 0, .ns⟩) sourceCall.ops := sourceCall.source

theorem local_peak_and_return : storage.ledger.peak = 3 ∧ storage.returned = 1 :=
  returned_magic.local_observation

theorem returned_identity :
    (CallLifetimeContract.retained (SourceServices.localInputs program.env sourceCall.ops)
      storage.ledger).map Lifetimes.Lease.key = [(.anc, 40)] := by decide +kernel

theorem local_prefix_bound {front rest : List SysOp} {middle : Lifetimes.Ledger}
    (partition : CallLifetimeContract.ordered program.env sourceCall.ops = front ++ rest)
    (ran : Lifetimes.run timing program.env front
      (Lifetimes.initial (SourceServices.localInputs program.env sourceCall.ops)) = some middle) :
    middle.live.length ≤ 3 := storage.prefix_bound partition ran

def originalMemory := (CallMemory.certify returned_magic.timing returned_magic.program.env
  (returned_magic.sourceCall.ops.map CallMemory.Action.primitive)
  (SourceServices.localInputs returned_magic.program.env returned_magic.sourceCall.ops)).get
    (by decide +kernel)

theorem action_images :
    List.Forall₂ (IdentityTransport.ActionImage relocation returned_magic.program.env program.env)
      (returned_magic.sourceCall.ops.map CallMemory.Action.primitive)
      (sourceCall.ops.map CallMemory.Action.primitive) := by decide +kernel

def transportedMemory := IdentityTransport.localMemory relocation
  returned_magic.program.env program.env actual_call_images action_images originalMemory

theorem canonical_summary : SourceServices.memorySummary storage transportedMemory =
    IdentityTransport.frameSummary relocation
      (SourceServices.memorySummary returned_magic.storage originalMemory) :=
  IdentityTransport.memorySummary_image relocation returned_magic.program.env program.env
    actual_call_images action_images returned_magic.storage originalMemory

theorem target_summary_agrees : SourceServices.memorySummary storage transportedMemory =
    (source_services.block.actions.filterMap (fun action ↦ match action with
      | .call summary => some summary | .primitive _ => none)).head?.get (by decide +kernel) :=
  by decide +kernel

theorem observed : TextResourceAudit.ScheduledMatches certificate 3 6000 := by decide +kernel

#verify_clean actual_call_images
#verify_clean storage
#verify_clean services
#verify_clean source_bound
#verify_clean local_peak_and_return
#verify_clean returned_identity
#verify_clean local_prefix_bound
#verify_clean transportedMemory
#verify_clean canonical_summary
#verify_clean target_summary_agrees
#verify_clean observed
#verify_clean vm_certificate
end FormalRV.Examples.CallStorage.IdentityContractProofs

namespace FormalRV.Examples.CallStorage.IdentityCompositeContractProofs
open FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.Examples.MixedSystemCalls
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def sourceCall := (CallServiceContract.certify 64 mixed_two.timing
  (VerifiedResources.factoryDemand mixed_two.factories) mixed_two.program.witness []
  mixed_two.program.gadgets mixed_two.specFields [] 0 "checkedPair" [.lit 0, .lit 0, .lit 0]
  ⟨.lit 0, .ns⟩).get (by decide +kernel)

def targetCall := (CallServiceContract.certify 64 IdentityProofs.Relocated.timing
  (VerifiedResources.factoryDemand IdentityProofs.Relocated.factories)
  IdentityProofs.Relocated.program.witness [] IdentityProofs.Relocated.program.gadgets
  IdentityProofs.Relocated.specFields [] 0 "checkedPair" [.lit 0, .lit 0, .lit 0]
  ⟨.lit 0, .ns⟩).get (by decide +kernel)

def original := (CallLifetimeContract.certify mixed_two.timing mixed_two.program.env
  mixed_two.specFields "checkedPair" 0 10700 sourceCall.ops).get (by decide +kernel)

theorem actual_images :
    List.Forall₂ (IdentityTransport.OpImage IdentityProofs.relocation mixed_two.program.env
      IdentityProofs.Relocated.program.env) sourceCall.ops targetCall.ops := by decide +kernel

def transported := IdentityTransport.lifetimeContract IdentityProofs.relocation
  mixed_two.program.env IdentityProofs.Relocated.program.env actual_images original

theorem borrowed_once : SourceServices.localInputs IdentityProofs.Relocated.program.env
    targetCall.ops = [(.data, 1)] := by decide +kernel

theorem local_bounds : transported.ledger.peak ≤ 2 ∧ transported.returned = 0 :=
  ⟨transported.peakBound, by decide +kernel⟩

#verify_clean actual_images
#verify_clean transported
#verify_clean borrowed_once
#verify_clean local_bounds
end FormalRV.Examples.CallStorage.IdentityCompositeContractProofs
