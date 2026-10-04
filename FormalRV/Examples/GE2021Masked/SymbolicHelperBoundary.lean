import FormalRV.Examples.GE2021Masked.HelperBoundary
import FormalRV.QParamSpecSys.Public.PublicGadgetArguments

/-! Apply the real caller's extraction contract under arbitrary loop-local expressions.
Only scalar scope, call-stack freshness and separation of borrowed/private qubits are required
from the caller. Its internal lifetime, routing, record and service proofs are reused intact.
-/
namespace FormalRV.Examples.GE2021Masked.SymbolicHelperBoundary
open FormalRV.System.SysProg FormalRV.QEC.Parametric QParamSpecSys Materialize
open GE2021PreparationShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

def value (globals locals : Bindings) (expression : IdxExpr) :=
  expression.eval (envOf (locals ++ globals))

theorem arguments (globals locals : Bindings) (data ancilla syndrome : IdxExpr) :
    SourceCompletion.arguments globals locals Input.ancilla [data, ancilla, syndrome] =
      SourceCompletion.arguments globals [] Input.ancilla
        (PlacementBoundary.args (value globals locals data) (value globals locals ancilla)
          (value globals locals syndrome)) := rfl

noncomputable def child (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time) :
    SourceServices.Block Input.timing HelperInput.helpers globals (HelperBoundary.fields globals)
      (VerifiedResources.factoryDemand [])
      (SourceCompletion.arguments globals locals Input.ancilla [data, ancilla, syndrome])
      ("surfaceRoundLogicalAncilla" :: active)
      (SourceCompletion.start globals locals offset time) Input.ancilla.body :=
  PublicGadgetArguments.child (oldTime := PlacementBoundary.time)
    (arguments globals locals data ancilla syndrome) (by rfl)
    (HelperBoundary.child globals active (value globals locals data) (value globals locals ancilla)
      (value globals locals syndrome) (SourceCompletion.start globals locals offset time))

noncomputable def certificate (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (separate : value globals locals data + 729 ≤ value globals locals ancilla) :
    PublicGadgetContract.Certificate (locals := locals) (active := active) (offset := offset)
      (name := "surfaceRoundLogicalAncilla") (args := [data, ancilla, syndrome]) (time := time)
      (gadget := Input.ancilla) HelperInput.interfaces
      (child globals locals active offset data ancilla syndrome time) :=
  PublicGadgetArguments.certificate (oldTime := PlacementBoundary.time)
    (arguments globals locals data ancilla syndrome) (by rfl) _
    (HelperBoundary.certificate globals active (value globals locals data)
      (value globals locals ancilla) (value globals locals syndrome)
      (SourceCompletion.start globals locals offset time) separate)

noncomputable def call (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (separate : value globals locals data + 729 ≤ value globals locals ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false)
    (scope : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true) :=
  PublicGadgetContract.close (locals := locals) (active := active) (offset := offset)
    (name := "surfaceRoundLogicalAncilla") (args := [data, ancilla, syndrome]) (time := time)
    (gadget := Input.ancilla) fresh (by rfl) scope (by rfl)
    (child globals locals active offset data ancilla syndrome time)
    (certificate globals locals active offset data ancilla syndrome time separate)

theorem one_opaque_action (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (separate : value globals locals data + 729 ≤ value globals locals ancilla)
    (fresh : active.contains "surfaceRoundLogicalAncilla" = false)
    (scope : ([data, ancilla, syndrome].all (exprClosed (locals ++ globals)) &&
      exprClosed (locals ++ globals) time.value) = true) :
    (call globals locals active offset data ancilla syndrome time separate fresh scope).actions.length =
      1 := rfl

theorem all_services (globals locals : Bindings) (active : List String) (offset : Nat)
    (data ancilla syndrome : IdxExpr) (time : Time)
    (separate : value globals locals data + 729 ≤ value globals locals ancilla)
    (axis : MachineContract.Axis) (instant : Nat) :
    GadgetServices.load (child globals locals active offset data ancilla syndrome time).groups
      axis instant ≤ PlacementContract.profile.capacity axis :=
  (certificate globals locals active offset data ancilla syndrome time separate).services axis instant

#verify_clean arguments
#verify_clean child
#verify_clean certificate
#verify_clean call
#verify_clean one_opaque_action
#verify_clean all_services
end FormalRV.Examples.GE2021Masked.SymbolicHelperBoundary
