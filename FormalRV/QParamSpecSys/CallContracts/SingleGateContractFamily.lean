import FormalRV.QParamSpecSys.CallContracts.QuantifiedCallSynthesis
import FormalRV.QParamSpecSys.CallContracts.SingleGateCall

/-! Adapt the universally proved H implementation to body-contract synthesis. The source body
is inspected only for its constructor; physical lifetime and opaque-memory proofs are reused.
-/
namespace FormalRV.QParamSpecSys.SingleGateContractFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize SourceServices
open QuantifiedCallSynthesis SymbolicCallContract
set_option autoImplicit false

theorem primitive_shape {timing : SysParams} {gadgets : List SysGadget} {globals : Bindings}
    {fields : List (String × Nat)} {extra : MachineContract.Axis → SysOp → Nat}
    {locals : Bindings} {active : List String} {offset : Nat} {op : SysOp}
    (child : Block timing gadgets globals fields extra locals active offset (.op op)) :
    child.groups.flatMap GadgetServices.CertifiedGroup.ops =
        [instantiateOp (locals ++ globals) offset op] ∧
      child.actions = [.primitive (instantiateOp (locals ++ globals) offset op)] := by
  rcases child with ⟨groups, actions, layout, registry⟩
  cases layout with
  | op closed actual => simp [actual]

def family (context : SingleGateCall.Context) :
    Family context.timing context.gadgets context.globals context.fields
      (VerifiedResources.factoryDemand context.factories) where
  name := context.name
  prove locals active offset args time request child := by
    rcases request with ⟨g, fresh, found, closed, spanClosed⟩
    have actualG := Option.some.inj (found.symm.trans context.found)
    subst g
    match args with
    | [argument] =>
      let i := argument.eval (envOf (locals ++ context.globals)) []
      let start := SourceCompletion.start context.globals locals offset time
      have shape := primitive_shape child
      have instanceEq : instantiateOp
          (SourceCompletion.arguments context.globals locals
            (SingleGateCall.gadget context.name context.formal context.span) [argument] ++
              context.globals) start (SingleGateCall.template context.formal) =
          SingleGateCall.operation i start := by
        simp [SourceCompletion.arguments, SingleGateCall.gadget, instantiateOp, literalBindings,
          substOp, substIdx, SingleGateCall.template, SingleGateCall.operation, i,
          List.find?, Time.toNs, nexpr_eval]
      rw [instanceEq] at shape
      let proof : CallContractAssembly.LocalProof context.timing (envOf context.globals)
          context.fields context.name start (start + context.span)
          (child.groups.flatMap GadgetServices.CertifiedGroup.ops) child.actions := by
        rw [shape.1, shape.2]
        exact ⟨SingleGateCall.storage context i start, SingleGateCall.memory context i start,
          Nat.le_refl _, Nat.le_refl _, List.Perm.refl _⟩
      if admitted : ReservationAdmission.parentFits child.groups
          (SingleGateCall.parent context start) = true then
        exact some ⟨proof, SingleGateCall.profile, context.namedProfile, admitted⟩
      else exact none
    | _ => exact none

#verify_clean primitive_shape
#verify_clean family
end FormalRV.QParamSpecSys.SingleGateContractFamily
