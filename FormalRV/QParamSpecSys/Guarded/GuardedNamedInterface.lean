import FormalRV.QParamSpecSys.Guarded.GuardedInterfaceInference
import FormalRV.QParamSpecSys.Instrument.PotentialInventoryAssembly
import FormalRV.QParamSpecSys.Parametric.ParametricCallAssembly

/-! Resolve a guarded call's actual arguments, potential body and written resource clause
into one fixed opaque interface. The certificate establishes source/quantity/identity binding.
It deliberately does not prove that a potential branch union is executable. Local state and
service contracts must still establish each path, and actual returned leases must match the
written return count.
-/
namespace FormalRV.QParamSpecSys.GuardedNamedInterface
open FormalRV.System.SysProg FormalRV.QEC.Parametric Materialize
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open ParametricCallAssembly (Specifications callFields resourceClosed)
set_option autoImplicit false

structure Certificate (gadgets : List SysGadget) (globals locals : Bindings)
    (specs : Specifications) (fuel offset : Nat) (name : String)
    (args : List IdxExpr) (time : Time) where
  gadget : SysGadget
  found : gadgets.find? (fun g ↦ g.name == name) = some gadget
  closed : (args.length == gadget.formals.length &&
    args.all (exprClosed (locals ++ globals)) && exprClosed (locals ++ globals) time.value) = true
  spanClosed : exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
    gadget.span.value = true
  fieldsClosed : resourceClosed specs globals locals name gadget args = true
  potential : PotentialInventoryAssembly.Reified (SystemPotentialSSA.executionInventory gadgets globals
    fuel (envOf (SourceCompletion.arguments globals locals gadget args ++ globals))
    (SourceCompletion.start globals locals offset time) gadget.body)
  budget : AuthoredResourceSpec.Budget
  namedBudget : AuthoredResourceSpec.readBudget (callFields specs globals locals name gadget args)
    (name ++ "_") = some budget
  profile : GadgetServices.Profile
  namedProfile : GadgetServiceSpec.readProfile (callFields specs globals locals name gadget args)
    name = some profile
  returned : Nat
  namedReturn : CallLifetimeContract.returnCount (callFields specs globals locals name gadget args)
    name = some returned
  duration : SourceCompletion.span globals locals gadget args ≤ budget.runtimeNs
  inferred : GuardedInterfaceInference.Certificate (envOf globals) potential.ops
    ⟨SourceCompletion.start globals locals offset time,
      SourceCompletion.start globals locals offset time +
        SourceCompletion.span globals locals gadget args, profile⟩ budget.qubits

def infer (gadgets : List SysGadget) (globals locals : Bindings) (specs : Specifications)
    (fuel offset : Nat) (name : String) (args : List IdxExpr) (time : Time) :
    Option (Certificate gadgets globals locals specs fuel offset name args time) := do
  match found : gadgets.find? (fun g ↦ g.name == name) with
  | none => none
  | some gadget =>
    if closed : (args.length == gadget.formals.length &&
        args.all (exprClosed (locals ++ globals)) && exprClosed (locals ++ globals) time.value) = true then
      if spanClosed : exprClosed (SourceCompletion.arguments globals locals gadget args ++ globals)
          gadget.span.value = true then
        if fieldsClosed : resourceClosed specs globals locals name gadget args = true then do
          let potential ← PotentialInventoryAssembly.build gadgets globals fuel
            (SourceCompletion.arguments globals locals gadget args ++ globals)
            (SourceCompletion.start globals locals offset time) gadget.body
          let fields := callFields specs globals locals name gadget args
          match namedBudget : AuthoredResourceSpec.readBudget fields (name ++ "_"),
              namedProfile : GadgetServiceSpec.readProfile fields name,
              namedReturn : CallLifetimeContract.returnCount fields name with
          | some budget, some profile, some returned =>
            if duration : SourceCompletion.span globals locals gadget args ≤ budget.runtimeNs then do
              let inferred ← GuardedInterfaceInference.infer (envOf globals) potential.ops
                ⟨SourceCompletion.start globals locals offset time,
                  SourceCompletion.start globals locals offset time +
                    SourceCompletion.span globals locals gadget args, profile⟩ budget.qubits
              return ⟨gadget, found, closed, spanClosed, fieldsClosed, potential, budget, namedBudget,
                profile, namedProfile, returned, namedReturn, duration, inferred⟩
            else none
          | _, _, _ => none
        else none
      else none
    else none

variable {gadgets : List SysGadget} {globals locals : Bindings} {specs : Specifications}
  {fuel offset : Nat} {name : String} {args : List IdxExpr} {time : Time}

def Certificate.allowed
    (contract : Certificate gadgets globals locals specs fuel offset name args time) : Language :=
  SystemExecutionPaths.language gadgets globals fuel
    (envOf (SourceCompletion.arguments globals locals contract.gadget args ++ globals))
    (SourceCompletion.start globals locals offset time) contract.gadget.body

theorem Certificate.within
    (contract : Certificate gadgets globals locals specs fuel offset name args time) :
    GuardedCallContracts.Within (envOf globals) contract.inferred.interface contract.allowed :=
  contract.inferred.source_within gadgets globals fuel _ _ _ contract.potential.exact

/-- All branches use the exact named qubit and service envelope at this invocation. -/
theorem Certificate.written
    (contract : Certificate gadgets globals locals specs fuel offset name args time) :
    contract.inferred.interface.borrowed.length + contract.inferred.interface.privateSlots =
      contract.budget.qubits ∧
    contract.inferred.interface.reservation.profile = contract.profile ∧
    contract.inferred.interface.reservation.finishNs -
      contract.inferred.interface.reservation.startNs ≤ contract.budget.runtimeNs := by
  refine ⟨contract.inferred.budget, ?_, ?_⟩
  · rw [contract.inferred.window]
  · rw [contract.inferred.window]
    simpa only [Nat.add_sub_cancel_left] using contract.duration

/-- Seal separately proved state and service contracts using the inferred boundary. Caller
proofs receive the canonical implementation and the actual, checked return-count equation. -/
theorem Certificate.enclose {timing : SysParams}
    {factories : List VerifiedResources.FactoryFootprint}
    (contract : Certificate gadgets globals locals specs fuel offset name args time)
    (pre post : GuardedStateAssembly.Assertion) (fact : List SysOp → Prop)
    (state : GuardedStateAssembly.Contract timing (envOf globals)
      (contract.inferred.interface.borrowed.length + contract.inferred.interface.privateSlots)
      contract.allowed pre post)
    (services : GuardedServiceContracts.Contract timing (envOf globals) factories
      contract.inferred.interface.reservation contract.allowed fact)
    (returned : ∀ memory protocol, post memory protocol →
      (contract.inferred.interface.summary
        (CallLifetimeContract.retained contract.inferred.interface.borrowed memory)).valid = true ∧
      (CallLifetimeContract.retained contract.inferred.interface.borrowed memory).length =
        contract.returned)
    (protocol : Protocol.State)
    (entry : pre (Lifetimes.initial contract.inferred.interface.borrowed) protocol)
    (events : List Event) (permitted : contract.allowed events) :
    ∃ implementation : Implementation timing (envOf globals)
        (VerifiedResources.factoryDemand factories) contract.inferred.interface protocol events,
      post implementation.body.execution.memoryAfter implementation.body.execution.protocolAfter ∧
      fact implementation.body.ops ∧ implementation.summary.outputs.length = contract.returned := by
  obtain ⟨implementation, after, facts⟩ := GuardedCallContracts.enclose state services
    contract.within (fun m p h ↦ (returned m p h).1) protocol entry events permitted
  exact ⟨implementation, after, facts, (returned _ _ after).2⟩

#verify_clean infer
#verify_clean Certificate.within
#verify_clean Certificate.written
#verify_clean Certificate.enclose
end FormalRV.QParamSpecSys.GuardedNamedInterface
