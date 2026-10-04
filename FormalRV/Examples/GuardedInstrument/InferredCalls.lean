import FormalRV.Examples.GuardedInstrument.NestedCalls
import FormalRV.QParamSpecSys.Guarded.GuardedNamedInterface

/-! Automatic argument, source-path and interface assembly for the existing nested guarded
example. The established local state and service proofs are reused without rerunning the
callee checker. This specializes the global parameter to zero, while actual call arguments
come from a separate caller loop scope. The two senses inside the batch still execute.
-/
namespace FormalRV.Examples.GuardedInstrument.InferredCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QEC.Parametric
open SystemInstrumentPaths SystemInstrumentTrace GuardedCallInterface
open NestedState
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

sys_resource_expressions fields from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"
sys_def currentInput from "FormalRV/Examples/GuardedInstrument/nested_ssa.sysprog"

theorem source_current : currentInput = NestedResources.currentSource := rfl

def globals : Materialize.Bindings := [("n", 0)]
def locals : Materialize.Bindings := [("i", 2)]
def args : List IdxExpr := [.mul (.lit 2) (.var "i")]
def start : Time := ⟨.lit 0, .ns⟩
def specs := ParametricCallAssembly.namedExpressions fields

def inferred (batch : Bool) := (GuardedNamedInterface.infer
  NestedResources.currentSource.gadgets globals locals specs 1 8000
  (if batch then "batch" else "sense") args start).get (by
    cases batch <;> decide +kernel)

theorem global_environment : Materialize.envOf globals = env := by
  funext key
  simp [globals, Materialize.envOf, env]
  split <;> rfl

theorem resolved_interface (batch : Bool) :
    (inferred batch).inferred.interface =
      NestedCalls.interface 8000 (if batch then 4000 else 2000) ∧
    (inferred batch).returned = 0 ∧
    (inferred batch).potential.ops.length = (if batch then 8 else 4) := by
  have same (a b : Interface) (window : a.reservation = b.reservation)
      (inputs : a.borrowed = b.borrowed) (keys : a.privateKeys = b.privateKeys)
      (slots : a.privateSlots = b.privateSlots) : a = b := by
    cases a; cases b
    cases window; cases inputs; cases keys; cases slots
    rfl
  cases batch <;> refine ⟨same _ _ ?_ ?_ ?_ ?_, by decide +kernel⟩
  all_goals decide +kernel

theorem resolved_gadget (batch : Bool) :
    (inferred batch).gadget =
      NestedResources.currentSource.gadgets[if batch then 1 else 0]'(by
        cases batch <;> decide +kernel) := by
  cases batch <;> decide +kernel

theorem sense_language : (inferred false).allowed = senseLanguage 0 4 8000 := by
  unfold GuardedNamedInterface.Certificate.allowed
  rw [resolved_gadget]
  rfl

theorem batch_language : (inferred true).allowed = batchLanguage 0 4 8000 := by
  unfold GuardedNamedInterface.Certificate.allowed
  rw [resolved_gadget]
  change trips (fun j ↦ senseLanguage 0 (2 * 2 + (0 + j))
    (8000 + j * 2000 + 0)) (List.range 2) = _
  simp only [batchLanguage, Nat.zero_add, Nat.add_zero]

/-- The automatically resolved named call seals the existing local contracts. Both the
taken and skipped pulse paths receive the same whole-call resource envelope. -/
theorem sealed (batch : Bool) (events : List Event)
    (allowed : (inferred batch).allowed events) :
    ∃ implementation : Implementation timing (Materialize.envOf globals) (VerifiedResources.factoryDemand [])
        (inferred batch).inferred.interface (Protocol.initial []) events,
      NestedServices.Facts (if batch then 2 else 1) implementation.body.ops ∧
      implementation.summary.outputs.length = 0 := by
  cases batch
  · have state := sense_contract 0 4 8000
    have services := NestedServices.sense_service 0 4 8000
    have sealed := (inferred false).enclose (timing := timing) (factories := [])
      (Ready 4 8000) (Ready 5 10000)
      (NestedServices.Facts 1)
    simp only [(resolved_interface false).1, global_environment, sense_language] at sealed
    obtain ⟨implementation, _, facts, returned⟩ := sealed state services
      (fun memory protocol after ↦ ⟨NestedCalls.return_valid 8000 2000 5 memory protocol after,
        by
          change (CallLifetimeContract.retained [(.data, 0)] memory).length = _
          rw [NestedCalls.returned_empty _ _ _ _ after]
          exact (resolved_interface false).2.1.symm⟩)
      (Protocol.initial []) (NestedCalls.entry_ready 4 8000) events
      (sense_language ▸ allowed)
    exact ⟨implementation, facts, by simpa only [(resolved_interface false).2.1] using returned⟩
  · have state := batch_contract 0 4 8000
    have services := NestedServices.batch_service 0 4 8000
    have sealed := (inferred true).enclose (timing := timing) (factories := [])
      (Ready 4 8000) (Ready 6 12000)
      (NestedServices.Facts 2)
    simp only [(resolved_interface true).1, global_environment, batch_language] at sealed
    obtain ⟨implementation, _, facts, returned⟩ := sealed state services
      (fun memory protocol after ↦ ⟨NestedCalls.return_valid 8000 4000 6 memory protocol after,
        by
          change (CallLifetimeContract.retained [(.data, 0)] memory).length = _
          rw [NestedCalls.returned_empty _ _ _ _ after]
          exact (resolved_interface true).2.1.symm⟩)
      (Protocol.initial []) (NestedCalls.entry_ready 4 8000) events
      (batch_language ▸ allowed)
    exact ⟨implementation, facts, by simpa only [(resolved_interface true).2.1] using returned⟩

theorem insufficient_fuel_refused :
    (GuardedNamedInterface.infer NestedResources.currentSource.gadgets globals locals specs
      0 8000 "batch" args start).isNone = true := by decide +kernel

theorem unbound_argument_refused :
    (GuardedNamedInterface.infer NestedResources.currentSource.gadgets globals [] specs
      1 8000 "batch" args start).isNone = true := by decide +kernel

#verify_clean inferred
#verify_clean source_current
#verify_clean global_environment
#verify_clean resolved_interface
#verify_clean resolved_gadget
#verify_clean sense_language
#verify_clean batch_language
#verify_clean sealed
#verify_clean insufficient_fuel_refused
#verify_clean unbound_argument_refused
end FormalRV.Examples.GuardedInstrument.InferredCalls
