import FormalRV.Examples.GE2021PreparationShared.RelocatedPublic

/-! A complete public preparation contract for every address pair and entry epoch.
The caller sees one ownership action and one service envelope, with source-linked
upper and scheduling-independent lower bounds inherited from the same implementation. -/
namespace FormalRV.Examples.GE2021PreparationShared.RelocatedCall
open FormalRV.System.SysProg QParamSpecSys Materialize
open RelocatedPublic (args time)
open EncoderInput (env)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem nonempty (abase sbase : Nat) :
    (RelocatedPublic.child abase sbase).groups.flatMap GadgetServices.CertifiedGroup.ops ≠ [] := by
  rw [RelocatedPublic.exact_ops]
  intro empty
  have normalized := RelocatedActions.operations abase sbase
  rw [empty, List.map_nil] at normalized
  exact RetainedClock.nonempty (List.map_eq_nil_iff.mp normalized.symm)

noncomputable def child (abase sbase epoch : Nat) :=
  PublicGadgetClock.child (locals := []) (active := []) (offset := 0)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (RelocatedPublic.child abase sbase) epoch

noncomputable def certificate (abase sbase epoch : Nat) :
    PublicGadgetContract.Certificate (locals := []) (active := []) (offset := 0+epoch)
      (name := "prepareYReturn") (args := args abase sbase) (time := time)
      (gadget := RelocationInput.gadget) RelocationInput.interfaces (child abase sbase epoch) :=
  PublicGadgetClock.certificate (locals := []) (active := []) (offset := 0)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (RelocatedPublic.child abase sbase)
    (RelocatedPublic.certificate abase sbase) (by rfl) (nonempty abase sbase) epoch

noncomputable def call (abase sbase epoch : Nat) :=
  PublicGadgetContract.close (locals := []) (active := []) (offset := 0+epoch)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (by rfl) (by rfl) (by rfl) (by rfl)
    (child abase sbase epoch) (certificate abase sbase epoch)

theorem exact_ops (abase sbase epoch : Nat) :
    (child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops =
      RelocatedOperations.atEpoch abase sbase epoch := by
  rw [child, PublicGadgetClock.operations, RelocatedPublic.exact_ops]
  rfl

theorem one_opaque_action (abase sbase epoch : Nat) :
    (call abase sbase epoch).actions.length = 1 := rfl

theorem one_service_reservation (abase sbase epoch : Nat) :
    (call abase sbase epoch).groups.length = 1 := rfl

theorem upper (abase sbase epoch : Nat) :
    TextResourceAudit.completionNs Input.timing env
      ((child abase sbase epoch).groups.flatMap GadgetServices.CertifiedGroup.ops) ≤
      epoch+11396320 := by
  rw [exact_ops]
  exact RelocatedResources.upper abase sbase epoch

theorem services (abase sbase epoch : Nat) (axis : MachineContract.Axis) (t : Nat) :
    GadgetServices.load (child abase sbase epoch).groups axis t ≤
      (certificate abase sbase epoch).resources.profile.capacity axis :=
  (certificate abase sbase epoch).services axis t

/-- Two independent applications of the same saved theorem use the actual control's parameters.
This does not claim that the enclosing two-call program has been composed in Lean. -/
theorem concrete_calls :
    (call 17 13 7).actions.length = 1 ∧ (call 30000 40000 11396367).actions.length = 1 :=
  ⟨one_opaque_action _ _ _, one_opaque_action _ _ _⟩

set_option maxHeartbeats 100000 in
theorem large_coordinates :
    (call 1000000000000 1000000000000000 1000000000000000000).actions.length = 1 :=
  one_opaque_action _ _ _

#verify_clean nonempty
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean exact_ops
#verify_clean one_opaque_action
#verify_clean one_service_reservation
#verify_clean upper
#verify_clean services
#verify_clean concrete_calls
#verify_clean large_coordinates
end FormalRV.Examples.GE2021PreparationShared.RelocatedCall
