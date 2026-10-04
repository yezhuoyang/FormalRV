import FormalRV.Examples.GuardedNamedPorts.RegistryResources
import FormalRV.QParamSpecSys.Instrument.SystemCallRebinding

/-! The scoped caller rewrite preserves the actual branch-sensitive executor for arbitrary
quantum/control leaf algebras and call fuel. This is stronger than event-language equality;
it proves this particular source rewrite, not correctness of external QEC lowering.
-/
namespace FormalRV.Examples.GuardedNamedPorts.Registry

open FormalRV.System.SysProg FormalRV.QParamSpecSys FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentConservation SystemCallRebinding Materialize

variable {α : Type*}

theorem same_run (slow : Bool) (leaf : Leaf α) (calls : Calls α) :
    run leaf calls (env slow) 0 (scopedFile slow).body =
      run leaf calls (env slow) 0 (file slow).body := by
  rw [scoped_shape, Hierarchy.root_shape]
  have invoked :
      run leaf calls (env slow) 0
        (.forRange "i" (.lit 3) (.lit 4) ⟨.lit 19000, .ns⟩
          (.call "batch" siteArgs ⟨.lit (startNs slow), .ns⟩)) =
      run leaf calls (env slow) 0
        (.call "batch" [.lit 1, .lit 0, .lit 2] ⟨.lit (startNs slow), .ns⟩) := by
    funext state
    simp only [run, nexpr_eval, Time.toNs, List.range_succ,
      List.range_zero, List.nil_append, Nat.zero_mul, Nat.add_zero,
      singleton_indices]
    simp [siteArgs, SystemInstrument.bind, nexpr_eval]
  funext state
  simpa only [run] using congrArg
    (fun tail ↦ follow (leaf (env slow) 0 Hierarchy.rootMeasure state)
      (fun next ↦ follow (leaf (env slow) 0 (Hierarchy.rootDecode slow) next)
        (fun last ↦ follow (leaf (env slow) 0 (Hierarchy.rootPulse slow) last) tail))) invoked

theorem same_execution (slow : Bool) (leaf : Leaf α) (fuel : Nat) :
    execute leaf (scopedFile slow).gadgets (scopedFile slow).witness fuel
      (envOf (scopedFile slow).witness) 0 (scopedFile slow).body =
    execute leaf (file slow).gadgets (file slow).witness fuel
      (env slow) 0 (file slow).body := by
  rw [(shared_inputs slow).1, (shared_inputs slow).2.1]
  rw [execute_eq_run_dispatch, execute_eq_run_dispatch]
  exact same_run slow leaf _

#verify_clean same_run
#verify_clean same_execution

end FormalRV.Examples.GuardedNamedPorts.Registry
