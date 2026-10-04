import FormalRV.Examples.GE2021PreparationShared.RelocatedActions
import FormalRV.Examples.GE2021PreparationShared.RelocatedServices
import FormalRV.QParamSpecSys.CallContracts.LocalProofInterval

/-! The parsed preparation's public resource boundary at arbitrary register bases.
One saved contract contains source, physical memory, opaque child memory, services,
routing and classical record effects. The caller receives one whole-call reservation. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedPublic
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem fields_compatible : SourceFieldExtension.Compatible Input.program.gadgets
    (PlacementContract.fields []) RelocationInput.fields := by
  intro name gadget found
  have member := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  simp only [beq_iff_eq] at same
  have present : name ∈ Input.program.gadgets.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, same⟩
  rw [RetainedPublic.library_names] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

noncomputable def child (abase sbase : Nat) :
    SourceServices.Block Input.timing RelocationInput.program.gadgets [] RelocationInput.fields
      (VerifiedResources.factoryDemand []) (RelocatedSource.bindings abase sbase)
      ["prepareYReturn"] 0 RelocationInput.gadget.body := by
  let saved := RelocatedBlock.block abase sbase ["prepareYReturn"] (by rfl)
  have moved := SourceFieldExtension.layout fields_compatible saved.layout
  exact ⟨saved.groups, saved.actions, GadgetTableExtension.layout RelocatedSource.lookups moved,
    (SourceFieldExtension.registry moved).some⟩

theorem exact_ops (abase sbase : Nat) :
    (child abase sbase).groups.flatMap GadgetServices.CertifiedGroup.ops =
      RelocatedSource.operations abase sbase :=
  RelocatedBlock.exact_ops abase sbase ["prepareYReturn"] (by rfl)

theorem exact_actions (abase sbase : Nat) :
    (child abase sbase).actions = RelocatedBlock.actions abase sbase :=
  RelocatedBlock.exact_actions abase sbase ["prepareYReturn"] (by rfl)

noncomputable def taggedProof (abase sbase : Nat) :
    CallContractAssembly.LocalProof Input.timing env RelocationInput.fields
      "prepareYReturn" 0 11396320 (RelocatedSource.operations abase sbase)
      (RelocatedBlock.actions abase sbase) :=
  (RelocatedActions.proof abase sbase).withFields RelocationInput.fields
    ((show AuthoredResourceSpec.readBudget RelocationInput.fields ("prepareYReturn" ++ "_") =
      AuthoredResourceSpec.readBudget RetainedInput.fields ("prepareYReturn" ++ "_") from rfl).trans
        (RelocatedActions.proof abase sbase).storage.named)
    ((show CallLifetimeContract.returnCount RelocationInput.fields "prepareYReturn" =
      CallLifetimeContract.returnCount RetainedInput.fields "prepareYReturn" from rfl).trans
        (RelocatedActions.proof abase sbase).storage.namedReturn)

theorem interface (abase sbase : Nat) :
    RelocationInput.declaration.instantiate (envOf (RelocatedSource.bindings abase sbase)) =
      RetainedRelocation.declaration abase sbase := RelocationInput.public_interface abase sbase

def args (abase sbase : Nat) : List IdxExpr := [.lit abase, .lit sbase]
def time : Time := ⟨.lit 0, .ns⟩

theorem span (abase sbase : Nat) :
    SourceCompletion.span [] [] RelocationInput.gadget (args abase sbase) = 11396320 := by rfl

theorem exact_groups (abase sbase : Nat) :
    (child abase sbase).groups =
      (RelocatedBlock.block abase sbase ["prepareYReturn"] (by rfl)).groups := rfl

noncomputable def resourceProof (abase sbase : Nat) :
    CallContractAssembly.LocalProof Input.timing env RelocationInput.fields "prepareYReturn"
      (SourceCompletion.start [] [] 0 time)
      (SourceCompletion.start [] [] 0 time +
        SourceCompletion.span [] [] RelocationInput.gadget (args abase sbase))
      ((child abase sbase).groups.flatMap GadgetServices.CertifiedGroup.ops)
      (child abase sbase).actions :=
  LocalProofInterval.transport
    (LocalProofNormalization.transport (taggedProof abase sbase) _ _
      (exact_ops abase sbase) (exact_actions abase sbase)) _ _ (by rfl)
    (by rw [span]; rfl)

theorem service_admission (abase sbase : Nat) :
    ReservationAdmission.parentFits (child abase sbase).groups
      ⟨SourceCompletion.start [] [] 0 time,
        SourceCompletion.start [] [] 0 time +
          SourceCompletion.span [] [] RelocationInput.gadget (args abase sbase),
        RetainedServices.parent.profile⟩ = true := by
  rw [span, exact_groups]
  exact RelocatedServices.admitted abase sbase ["prepareYReturn"] (by rfl)

noncomputable def resources (abase sbase : Nat) :
    SymbolicCallContract.Contract (locals := []) (active := []) (offset := 0)
      (name := "prepareYReturn") (args := args abase sbase) (time := time)
      (gadget := RelocationInput.gadget) (child abase sbase) where
  proof := resourceProof abase sbase
  profile := RetainedServices.parent.profile
  named := by rfl
  admitted := service_admission abase sbase

noncomputable def certificate (abase sbase : Nat) :
    PublicGadgetContract.Certificate (locals := []) (active := []) (offset := 0)
      (name := "prepareYReturn") (args := args abase sbase) (time := time)
      (gadget := RelocationInput.gadget) RelocationInput.interfaces (child abase sbase) where
  authored := RelocationInput.declaration
  named := by rfl
  resources := resources abase sbase
  memory := by
    change GadgetInterfaceSpec.Matches
      (RelocationInput.declaration.instantiate (envOf (RelocatedSource.bindings abase sbase))) env _
    rw [interface]
    change GadgetInterfaceSpec.Matches _ env
      (SourceServices.memorySummary (resourceProof abase sbase).storage
        (resourceProof abase sbase).memory)
    rw [resourceProof, LocalProofInterval.summary, LocalProofNormalization.transport_summary]
    rw [taggedProof, LocalProofNormalization.withFields_summary]
    exact RelocatedActions.public_memory abase sbase
  routing := by rw [exact_actions]; exact RelocatedActions.routing abase sbase
  protocol := by
    change PublicProtocolContract.Certificate
      (RelocationInput.declaration.instantiate (envOf (RelocatedSource.bindings abase sbase)))
      Input.timing env 0 (0 + SourceCompletion.span [] [] RelocationInput.gadget
        (args abase sbase)) _
    rw [interface, exact_ops, span, Nat.zero_add]
    exact RelocatedActions.protocol abase sbase

noncomputable def call (abase sbase : Nat) :=
  PublicGadgetContract.close (locals := []) (active := []) (offset := 0)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl)
    (child abase sbase) (certificate abase sbase)

theorem one_opaque_action (abase sbase : Nat) : (call abase sbase).actions.length = 1 := rfl
theorem one_service_reservation (abase sbase : Nat) : (call abase sbase).groups.length = 1 := rfl

#verify_clean fields_compatible
#verify_clean child
#verify_clean exact_ops
#verify_clean exact_actions
#verify_clean taggedProof
#verify_clean interface
#verify_clean span
#verify_clean exact_groups
#verify_clean resourceProof
#verify_clean service_admission
#verify_clean resources
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean one_service_reservation
end FormalRV.Examples.GE2021PreparationShared.RelocatedPublic
