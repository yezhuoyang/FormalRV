import FormalRV.Examples.GE2021PreparationShared.Images
import FormalRV.Examples.GE2021Round.LeafStorage
import FormalRV.Examples.GE2021Round.LeafProtocol
import FormalRV.Examples.GE2021Round.LeafServices
import FormalRV.QParamSpecSys.Relocation.BorrowedAncillaPlacement
import FormalRV.QParamSpecSys.CallMemory.ResourceTransportLifetime
import FormalRV.QParamSpecSys.Services.ResourceTransportServices

/-! The actual preparation extraction reuses the saved distance-27 data extraction proof.
The single local image check binds the compiler's ancilla implementation; it does not execute
the circuit, allocate a second ledger, or enumerate the preparation loop. -/
namespace FormalRV.Examples.GE2021PreparationShared.AncillaLeaf
open FormalRV.System.SysProg QParamSpecSys GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option Elab.async false

abbrev env := Images.env
abbrev placement := Images.placement

theorem same_timing : Input.timing = Resource.timing := by rfl

theorem images : List.Forall₂ (ResourceTransport.OpImage placement Resource.program.env env)
    LeafInput.leafOps Input.operations := Images.images

def storage := ResourceTransport.lifetimeContract placement Resource.program.env env
  images LeafStorage.storage

theorem peak : storage.ledger.peak = 1358 := by rfl

theorem borrowed_count :
    (CallLifetimeContract.borrowed env (CallLifetimeContract.ordered env Input.operations)).length =
      729 := by
  rw [ResourceTransport.borrowed_image placement Resource.program.env env
    (ResourceTransport.operations_ordered placement Resource.program.env env images),
    List.length_map, LeafInput.ordered, LeafInput.borrowed_exact]
  exact LeafInput.borrowed_data.length_eq.trans (by simp [VerifiedResources.dataInputs])

theorem private_qubits : storage.ledger.peak -
    (CallLifetimeContract.borrowed env (CallLifetimeContract.ordered env Input.operations)).length =
      629 := by rw [peak, borrowed_count]

def services : GadgetServices.CertifiedGroup Resource.timing env
    (VerifiedResources.factoryDemand Resource.factories) :=
  ResourceTransport.group placement Resource.timing Resource.factories
    ⟨LeafServices.parent, LeafInput.leafOps, LeafServices.admitted⟩ Input.operations images

theorem protocol : Protocol.run Input.timing env Input.operations (Protocol.initial []) =
    some (ResourceTransport.protocol placement Resource.protocol_leaf.final) := by
  rw [same_timing]
  change Protocol.run Resource.timing env Input.operations
    (ResourceTransport.protocol placement (Protocol.initial [])) = _
  rw [ResourceTransport.protocol_run placement Resource.timing images,
    Resource.protocol_leaf.run]
  rfl

#verify_clean same_timing
#verify_clean images
#verify_clean storage
#verify_clean peak
#verify_clean borrowed_count
#verify_clean private_qubits
#verify_clean services
#verify_clean protocol
end FormalRV.Examples.GE2021PreparationShared.AncillaLeaf
