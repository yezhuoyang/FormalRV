import FormalRV.Examples.GE2021PreparationShared.RetainedBoundary
import FormalRV.Examples.GE2021PreparationShared.RetainedRecords
import FormalRV.Examples.GE2021PreparationShared.RetainedRouting
import FormalRV.QParamSpecSys.CallContracts.SourceFieldExtension
import FormalRV.QParamSpecSys.SourceAssembly.SourceStackExtension
import FormalRV.QParamSpecSys.Public.PublicGadgetContract
import FormalRV.QParamSpecSys.CallContracts.CallProofOperations

/-! The complete public boundary of the returning preparation control.
Every component refers to the parsed wrapper library and its explicit declarations.
Closing the call exposes one reservation and one ownership action to the caller. -/
namespace FormalRV.Examples.GE2021PreparationShared.RetainedPublic
open FormalRV.System.SysProg QParamSpecSys Materialize EncoderInput RetainedPreparation
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem library_names : Input.program.gadgets.map (·.name) =
    ["surfaceRound", "surfaceRoundLogicalAncilla"] := by rfl

theorem fields_compatible : SourceFieldExtension.Compatible Input.program.gadgets
    (PlacementContract.fields []) RetainedInput.fields := by
  intro name gadget found
  have member := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  simp only [beq_iff_eq] at same
  have present : name ∈ Input.program.gadgets.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, same⟩
  rw [library_names] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem wrapper_fresh : ∀ gadget ∈ Input.program.gadgets,
    ["prepareYReturn"].contains gadget.name = false := by
  intro gadget member
  have present : gadget.name ∈ Input.program.gadgets.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, rfl⟩
  rw [library_names] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with equal | equal <;> simp [equal]

noncomputable def child : SourceServices.Block Input.timing RetainedInput.program.gadgets []
    RetainedInput.fields (VerifiedResources.factoryDemand []) [] ["prepareYReturn"] 0
    RetainedInput.gadget.body :=
  ⟨(block [] (by rfl)).groups, (block [] (by rfl)).actions,
    (by
      rw [RetainedInput.exact_body]
      exact GadgetTableExtension.layout RetainedBoundary.lookups
        (SourceFieldExtension.layout fields_compatible
          (SourceStackExtension.layout ["prepareYReturn"] wrapper_fresh (block [] (by rfl)).layout))),
    (SourceFieldExtension.block fields_compatible (block [] (by rfl))).registry⟩

theorem exact_ops : child.groups.flatMap GadgetServices.CertifiedGroup.ops = ops :=
  RetainedPreparation.exact_ops [] (by rfl)

def time : Time := ⟨.lit 0, .ns⟩

noncomputable def resources : SymbolicCallContract.Contract (locals := []) (active := [])
    (offset := 0) (name := "prepareYReturn") (args := []) (time := time)
    (gadget := RetainedInput.gadget) child where
  proof := CallProofOperations.transport RetainedStorage.proof _ exact_ops
  profile := RetainedServices.parent.profile
  named := RetainedServices.named
  admitted := RetainedServices.admitted

noncomputable def certificate : PublicGadgetContract.Certificate (locals := []) (active := [])
    (offset := 0) (name := "prepareYReturn") (args := []) (time := time)
    (gadget := RetainedInput.gadget) RetainedInput.interfaces child where
  authored := RetainedInput.declaration
  named := by rfl
  resources := resources
  memory := by
    change GadgetInterfaceSpec.Matches RetainedInput.declaration env _
    rw [show SourceServices.memorySummary resources.proof.storage resources.proof.memory =
        SourceServices.memorySummary RetainedStorage.storage RetainedStorage.proof.memory from
      CallProofOperations.summary RetainedStorage.proof _ exact_ops]
    exact RetainedStorage.public_memory
  routing := RetainedRouting.admitted
  protocol := by
    change PublicProtocolContract.Certificate RetainedInput.declaration Input.timing env
      0 11396320 _
    rw [exact_ops]
    exact RetainedRecords.certificate

noncomputable def call := PublicGadgetContract.close (locals := []) (active := [])
  (offset := 0) (name := "prepareYReturn") (args := []) (time := time)
  (gadget := RetainedInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl) child certificate

theorem one_opaque_action : call.actions.length = 1 := rfl
theorem one_service_reservation : call.groups.length = 1 := rfl

#verify_clean library_names
#verify_clean fields_compatible
#verify_clean wrapper_fresh
#verify_clean child
#verify_clean exact_ops
#verify_clean resources
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean one_service_reservation
end FormalRV.Examples.GE2021PreparationShared.RetainedPublic
