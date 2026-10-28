import FormalRV.Compile.Execution.Guarded.GuardedTargetExecution
import FormalRV.Examples.CompilerExport.AllFixtures

/-!
Complete actual T/Tdg trees expand with their runtime block guard retained. The trace leaf
records executed delivery instructions only; it is deliberately not a quantum measurement
semantics. These controls pin conditional execution and the subsequent fixed emitted band.
-/

namespace FormalRV.CompilerExportTests.GuardedTargetControls

open FormalRV.Compile FormalRV.QParamPPM
open GuardedTargetExecution

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option Elab.async false

def tExpansion := expand TInjection.target.gadgets 256 8 {} TInjection.target.body.spine
def tdgExpansion := expand TdgInjection.target.gadgets 256 8 {} TdgInjection.target.body.spine

theorem t_accepted : tExpansion.toOption.isSome = true := by decide
theorem tdg_accepted : tdgExpansion.toOption.isSome = true := by decide

def tTree : Action := tExpansion.toOption.get t_accepted
def tdgTree : Action := tdgExpansion.toOption.get tdg_accepted

theorem t_expanded : expand TInjection.target.gadgets 256 8 {} TInjection.target.body.spine = .ok tTree := by
  change tExpansion = .ok tTree
  have h := t_accepted
  cases he : tExpansion with
  | error e => rw [he] at h; change false = true at h; cases h
  | ok action => simp only [tTree, he]; rfl

theorem tdg_expanded : expand TdgInjection.target.gadgets 256 8 {} TdgInjection.target.body.spine = .ok tdgTree := by
  change tdgExpansion = .ok tdgTree
  have h := tdg_accepted
  cases he : tdgExpansion with
  | error e => rw [he] at h; change false = true at h; cases h
  | ok action => simp only [tdgTree, he]; rfl

def guards : Action → List (List TargetExecution.Pair)
  | .skip | .atom _ => []
  | .seq first second => guards first ++ guards second
  | .guard selectors body => selectors :: guards body

theorem t_guard_preserved : guards tTree = [[(4, 6)]] := by decide
theorem tdg_guard_preserved : guards tdgTree = [[(4, 6)]] := by decide

abbrev Delivery := MagicSpecies × String × TargetExecution.Pair

def deliveryTrace : TargetExecution.Action → TargetExecution.Step (List Delivery)
  | .preparation species family band, state =>
      [{ state with quantum := state.quantum ++ [(species, family, band)] }]
  | _, state => [state]

def input (taken : Bool) : TargetExecution.State (List Delivery) :=
  ⟨[], fun pair ↦ (pair == (4, 6)) && taken⟩

def trace (tree : Action) (taken : Bool) : List (List Delivery) :=
  (run deliveryTrace tree (input taken)).map TargetExecution.State.quantum

theorem t_false_delivery : trace tTree false = [[(.tState, "LogicalAncilla", (0, 1))]] := by decide
theorem t_true_delivery : trace tTree true =
    [[(.tState, "LogicalAncilla", (0, 1)), (.yState, "LogicalAncilla", (1, 2))]] := by decide

/-- Skipping the first Y leaves its reservation in place; the actual next delivery is band two. -/
theorem tdg_false_delivery : trace tdgTree false =
    [[(.tState, "LogicalAncilla", (0, 1)), (.yState, "LogicalAncilla", (2, 3))]] := by decide
theorem tdg_true_delivery : trace tdgTree true =
    [[(.tState, "LogicalAncilla", (0, 1)), (.yState, "LogicalAncilla", (1, 2)),
      (.yState, "LogicalAncilla", (2, 3))]] := by decide

#verify_clean t_accepted
#verify_clean tdg_accepted
#verify_clean t_expanded
#verify_clean tdg_expanded
#verify_clean t_guard_preserved
#verify_clean tdg_guard_preserved
#verify_clean t_false_delivery
#verify_clean t_true_delivery
#verify_clean tdg_false_delivery
#verify_clean tdg_true_delivery

end FormalRV.CompilerExportTests.GuardedTargetControls
