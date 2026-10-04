import FormalRV.Examples.GE2021Masked.PreparationInput
import FormalRV.Examples.GE2021PreparationShared.RelocatedCall
import FormalRV.QParamSpecSys.Public.PublicGadgetReuse

/-! The emitted preparation inherits its complete saved contract for every pair
of bases and every entry epoch. Callers receive one ownership action and one
service reservation. No preparation or extraction loop is replayed here. -/
namespace FormalRV.Examples.GE2021Masked.PreparationBoundary
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021PreparationShared
open RelocatedPublic (args time)
open EncoderInput (env)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def fields := ParametricResourceSpec.evaluate env PreparationInput.expressions

theorem compatible : SourceFieldExtension.Compatible RelocationInput.program.gadgets
    RelocationInput.fields fields := by
  intro name gadget found
  have member := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  simp only [beq_iff_eq] at same
  have present : name ∈ PreparationInput.helpers.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, same⟩
  rw [PreparationInput.helper_names] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem lookups : GadgetTableExtension.Preserves
    RelocationInput.program.gadgets PreparationInput.helpers := fun _ _ found ↦ found

noncomputable def child (abase sbase epoch : Nat) :=
  PublicGadgetReuse.child lookups compatible (RelocatedCall.child abase sbase epoch)

noncomputable def certificate (abase sbase epoch : Nat) :
    PublicGadgetContract.Certificate (locals := []) (active := []) (offset := 0+epoch)
      (name := "prepareYReturn") (args := args abase sbase) (time := time)
      (gadget := RelocationInput.gadget) PreparationInput.interfaces (child abase sbase epoch) :=
  PublicGadgetReuse.certificate lookups compatible (by rfl) (by rfl)
    (RelocatedCall.certificate abase sbase epoch)

noncomputable def call (abase sbase epoch : Nat) :=
  PublicGadgetContract.close (locals := []) (active := []) (offset := 0+epoch)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl)
    (child abase sbase epoch) (certificate abase sbase epoch)

theorem exact_ops (abase sbase epoch : Nat) :
    (child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      RelocatedOperations.atEpoch abase sbase epoch := RelocatedCall.exact_ops abase sbase epoch

theorem one_opaque_action (abase sbase epoch : Nat) :
    (call abase sbase epoch).actions.length = 1 := rfl

theorem one_service_reservation (abase sbase epoch : Nat) :
    (call abase sbase epoch).groups.length = 1 := rfl

theorem upper (abase sbase epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env
      ((child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) ≤
      epoch+11396320 := RelocatedCall.upper abase sbase epoch

theorem all_services (abase sbase epoch : Nat) (axis : MachineContract.Axis) (t : Nat) :
    GadgetServices.load (child abase sbase epoch).groups axis t ≤
      (certificate abase sbase epoch).resources.profile.capacity axis :=
  (certificate abase sbase epoch).services axis t

theorem written_bounds :
    AuthoredResourceSpec.readBudget fields "prepareYReturn_" =
      some (⟨1358, 11396320⟩ : AuthoredResourceSpec.Budget) ∧
    AuthoredResourceSpec.required fields "prepareYReturn_peak_qubits_min" = some 729 ∧
    AuthoredResourceSpec.required fields "prepareYReturn_runtime_ns_min" = some 9743500 :=
  ⟨rfl, rfl, rfl⟩

/-- Every admitted rescheduling of these instructions still needs the written
qubit and routing-work floors. The saved realized-bounds theorem supplies a
concrete member of this class, so this is not an empty-class lower bound. -/
theorem every_schedule (abase sbase epoch : Nat) {candidate : List SysOp}
    {after : Lifetimes.Ledger}
    (same : ProgramResourceBounds.SameInstructions
      ((child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) candidate)
    (begins : ∀ op ∈ candidate, epoch ≤ op.startAt.toNs env)
    (ran : Lifetimes.run Input.timing env candidate (Lifetimes.initial []) = some after)
    (ports : (after.live.map Lifetimes.Lease.key).Perm
      (PreparationLoopMemory.resident.map (RetainedRelocation.rho abase sbase).qubit))
    (admitted : MachineContract.check Input.timing env Input.supply after.peak candidate
      (VerifiedResources.factoryDemand []) = true) :
    729 ≤ after.peak ∧ epoch+9743500 ≤ TextResourceAudit.completionNs Input.timing env candidate := by
  rw [exact_ops] at same
  exact RelocatedResources.every_schedule abase sbase epoch same begins ran ports admitted

theorem realized_bounds (abase sbase epoch : Nat) :
    729 ≤ (RelocatedResources.ledger abase sbase epoch).peak ∧
    (RelocatedResources.ledger abase sbase epoch).peak ≤ 1358 ∧
    epoch+9743500 ≤ TextResourceAudit.completionNs Input.timing env
      ((child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
    TextResourceAudit.completionNs Input.timing env
      ((child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) ≤
      epoch+11396320 := by
  rw [exact_ops]
  exact RelocatedResources.realized_bounds abase sbase epoch

#verify_clean compatible
#verify_clean lookups
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean exact_ops
#verify_clean one_opaque_action
#verify_clean one_service_reservation
#verify_clean upper
#verify_clean all_services
#verify_clean written_bounds
#verify_clean every_schedule
#verify_clean realized_bounds
end FormalRV.Examples.GE2021Masked.PreparationBoundary
