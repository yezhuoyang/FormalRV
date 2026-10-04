import FormalRV.Examples.GE2021Masked.HelperInput
import FormalRV.Examples.GE2021PreparationShared.PlacementBoundary
import FormalRV.QParamSpecSys.Public.PublicGadgetReuse

/-! The real masked caller inherits the complete ancilla extraction boundary at arbitrary
addresses and times. Its readable interface, budgets and fixed machine are checked against
the saved proof. The caller still needs its own surgery/maintenance composition certificate.
-/
namespace FormalRV.Examples.GE2021Masked.HelperBoundary
open FormalRV.System.SysProg QParamSpecSys Materialize GE2021PreparationShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def fields (globals : Bindings) :=
  ParametricResourceSpec.evaluate (envOf globals) HelperInput.expressions

theorem compatible (globals : Bindings) :
    SourceFieldExtension.Compatible Input.program.gadgets
      (PlacementContract.fields globals) (fields globals) := by
  intro name gadget found
  have member := List.mem_of_find?_eq_some found
  have same := List.find?_some found
  simp only [beq_iff_eq] at same
  have present : name ∈ HelperInput.helpers.map (·.name) :=
    List.mem_map.mpr ⟨gadget, member, same⟩
  rw [HelperInput.helper_names] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

theorem lookups : GadgetTableExtension.Preserves Input.program.gadgets HelperInput.helpers := by
  intro name gadget found
  exact found

noncomputable def child (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) :=
  PublicGadgetReuse.child lookups (compatible globals)
    (PlacementBoundary.child globals active data ancilla syndrome epoch)

noncomputable def certificate (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla) :
    PublicGadgetContract.Certificate (locals := []) (active := active) (offset := epoch)
      (name := "surfaceRoundLogicalAncilla")
      (args := PlacementBoundary.args data ancilla syndrome) (time := PlacementBoundary.time)
      (gadget := Input.ancilla) HelperInput.interfaces
      (child globals active data ancilla syndrome epoch) :=
  PublicGadgetReuse.certificate lookups (compatible globals) (by rfl) (by rfl)
    (PlacementBoundary.certificate globals active data ancilla syndrome epoch separate)

noncomputable def call (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :=
  PublicGadgetContract.close (locals := []) (active := active) (offset := epoch)
    (name := "surfaceRoundLogicalAncilla")
    (args := PlacementBoundary.args data ancilla syndrome) (time := PlacementBoundary.time)
    (gadget := Input.ancilla) fresh (by rfl) (by rfl) (by rfl)
    (child globals active data ancilla syndrome epoch)
    (certificate globals active data ancilla syndrome epoch separate)

theorem one_opaque_action (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false) :
    (call globals active data ancilla syndrome epoch separate fresh).actions.length = 1 := rfl

theorem all_services (globals : Bindings) (active : List String)
    (data ancilla syndrome epoch : Nat) (separate : data + 729 ≤ ancilla)
    (axis : MachineContract.Axis) (time : Nat) :
    GadgetServices.load (child globals active data ancilla syndrome epoch).groups axis time ≤
      PlacementContract.profile.capacity axis :=
  (certificate globals active data ancilla syndrome epoch separate).services axis time

#verify_clean compatible
#verify_clean lookups
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean all_services
end FormalRV.Examples.GE2021Masked.HelperBoundary
