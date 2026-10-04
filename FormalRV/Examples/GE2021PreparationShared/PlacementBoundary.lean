import FormalRV.Examples.GE2021PreparationShared.PlacementProtocol
import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.CallContracts.CallProofOperations

/-! The complete public extraction boundary in the canonical call-contract type. The
human-readable declaration, source body, ownership, routing, records and every service axis
refer to the same implementation. No internal execution is a caller-supplied premise. -/
namespace FormalRV.Examples.GE2021PreparationShared.PlacementBoundary
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize GE2021Round
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option Elab.async false

def args (data ancilla syndrome : Nat) : List IdxExpr := [.lit data, .lit ancilla, .lit syndrome]
def time : Time := ⟨.lit 0, .ns⟩

def child (globals : Bindings) (active : List String) (data ancilla syndrome epoch : Nat) :
    SourceServices.Block Input.timing Input.program.gadgets globals (PlacementContract.fields globals)
      (VerifiedResources.factoryDemand [])
      (SourceCompletion.arguments globals [] Input.ancilla (args data ancilla syndrome))
      ("surfaceRoundLogicalAncilla" :: active) epoch Input.ancilla.body :=
  PrimitiveSourceAssembly.block
    (PlacementTemplate.source globals data ancilla syndrome epoch ("surfaceRoundLogicalAncilla" :: active))
    (by rfl)

theorem exact_ops (globals : Bindings) (active : List String) (data ancilla syndrome epoch : Nat) :
    (child globals active data ancilla syndrome epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      PlacementTemplate.ops globals data ancilla syndrome epoch :=
  PrimitiveSourceAssembly.exact_ops _ _

noncomputable def resources (globals : Bindings) (active : List String) (data ancilla syndrome epoch : Nat)
    (separate : data + 729 ≤ ancilla) :
    SymbolicCallContract.Contract (locals := []) (active := active) (offset := epoch)
      (name := "surfaceRoundLogicalAncilla") (args := args data ancilla syndrome) (time := time)
      (gadget := Input.ancilla) (child globals active data ancilla syndrome epoch) where
  proof := CallProofOperations.transport
    (PlacementContract.localProof globals data ancilla syndrome epoch separate) _
    (exact_ops globals active data ancilla syndrome epoch)
  profile := PlacementContract.profile
  named := PlacementContract.named_profile globals
  admitted := by
    change ReservationAdmission.parentFits
      (PrimitiveServiceGroups.groups Input.timing (envOf globals) (VerifiedResources.factoryDemand [])
        (PlacementTemplate.ops globals data ancilla syndrome epoch)) (PlacementContract.parent epoch) = true
    rw [PrimitiveServiceGroups.parent_eq]
    exact PlacementContract.services globals data ancilla syndrome epoch separate

noncomputable def certificate (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla) :
    PublicGadgetContract.Certificate (locals := []) (active := active) (offset := epoch)
      (name := "surfaceRoundLogicalAncilla") (args := args data ancilla syndrome) (time := time)
      (gadget := Input.ancilla) Input.interfaces (child globals active data ancilla syndrome epoch) where
  authored := AncillaBoundary.declaration
  named := by rfl
  resources := resources globals active data ancilla syndrome epoch separate
  memory := by
    change GadgetInterfaceSpec.Matches (PlacementMemory.declaration data ancilla syndrome) (envOf globals) _
    have agreement := (CallProofOperations.summary
      (PlacementContract.localProof globals data ancilla syndrome epoch separate) _
      (exact_ops globals active data ancilla syndrome epoch)).trans
      (PlacementMemory.exact_summary globals data ancilla syndrome epoch separate)
    exact agreement.symm ▸ PlacementMemory.public_memory (envOf globals) data ancilla syndrome epoch
  routing := PlacementProtocol.routing globals data ancilla syndrome epoch separate
  protocol := by
    change PublicProtocolContract.Certificate (PlacementMemory.declaration data ancilla syndrome)
      Input.timing (envOf globals) epoch (epoch + 353800) _
    rw [exact_ops]
    exact PlacementProtocol.certificate globals data ancilla syndrome epoch separate

noncomputable def call (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :=
  PublicGadgetContract.close (locals := []) (active := active) (offset := epoch)
    (name := "surfaceRoundLogicalAncilla") (args := args data ancilla syndrome) (time := time)
    (gadget := Input.ancilla) fresh (by rfl) (by rfl) (by rfl)
    (child globals active data ancilla syndrome epoch) (certificate globals active data ancilla syndrome epoch separate)

theorem one_opaque_action (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (call globals active data ancilla syndrome epoch separate fresh).actions.length = 1 := rfl

#verify_clean exact_ops
#verify_clean resources
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
end FormalRV.Examples.GE2021PreparationShared.PlacementBoundary
