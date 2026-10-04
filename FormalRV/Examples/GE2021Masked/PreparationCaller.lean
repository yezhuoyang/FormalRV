import FormalRV.Examples.GE2021Masked.PreparationBoundary
import FormalRV.QParamSpecSys.Public.PublicGadgetStack

/-! Apply the emitted preparation contract beneath an enclosing caller. Its
internal instructions and all resource/record proofs remain shared. Global
environment transport and the enclosing caller's own admission are separate. -/
namespace FormalRV.Examples.GE2021Masked.PreparationCaller
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021PreparationShared
open RelocatedPublic (args time)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def Fresh (active : List String) :=
  ∀ gadget ∈ PreparationInput.helpers, active.contains gadget.name = false

theorem call_fresh (active : List String) (fresh : Fresh active) :
    active.contains "prepareYReturn" = false :=
  fresh RelocationInput.gadget (List.mem_of_find?_eq_some
    (show PreparationInput.helpers.find? (fun gadget ↦ gadget.name == "prepareYReturn") =
      some RelocationInput.gadget from rfl))

noncomputable def child (active : List String) (fresh : Fresh active)
    (abase sbase epoch : Nat) :=
  PublicGadgetStack.child active fresh (PreparationBoundary.child abase sbase epoch)

noncomputable def certificate (active : List String) (fresh : Fresh active)
    (abase sbase epoch : Nat) :
    PublicGadgetContract.Certificate (locals := []) (active := active) (offset := 0+epoch)
      (name := "prepareYReturn") (args := args abase sbase) (time := time)
      (gadget := RelocationInput.gadget) PreparationInput.interfaces
      (child active fresh abase sbase epoch) :=
  PublicGadgetStack.certificate active fresh (PreparationBoundary.certificate abase sbase epoch)

noncomputable def call (active : List String) (fresh : Fresh active) (abase sbase epoch : Nat) :=
  PublicGadgetContract.close (locals := []) (active := active) (offset := 0+epoch)
    (name := "prepareYReturn") (args := args abase sbase) (time := time)
    (gadget := RelocationInput.gadget) (call_fresh active fresh) (by rfl) (by rfl) (by rfl)
    (child active fresh abase sbase epoch) (certificate active fresh abase sbase epoch)

theorem one_opaque_action (active : List String) (fresh : Fresh active) (abase sbase epoch : Nat) :
    (call active fresh abase sbase epoch).actions.length = 1 := rfl

theorem one_service_reservation (active : List String) (fresh : Fresh active)
    (abase sbase epoch : Nat) : (call active fresh abase sbase epoch).groups.length = 1 := rfl

theorem masked_stack : Fresh ["cPrepMasked"] := by
  intro gadget member
  have named : gadget.name ∈ PreparationInput.helpers.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, rfl⟩
  rw [PreparationInput.helper_names] at named
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with named | named | named <;> rw [named] <;> rfl

theorem masked_call (abase sbase epoch : Nat) :
    (call ["cPrepMasked"] masked_stack abase sbase epoch).actions.length = 1 :=
  one_opaque_action _ _ _ _ _

#verify_clean call_fresh
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean one_service_reservation
#verify_clean masked_stack
#verify_clean masked_call
end FormalRV.Examples.GE2021Masked.PreparationCaller
