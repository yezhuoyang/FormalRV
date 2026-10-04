import FormalRV.QParamSpecSys.CallExecution.ClosedLifetimeReordering
import FormalRV.QParamSpecSys.CallContracts.LocalContractOperations

namespace FormalRV.QParamSpecSys.LifetimeReuseTests
open FormalRV.System.SysProg Lifetimes
set_option autoImplicit false
set_option Elab.async false

def timing : SysParams := ⟨3, 5, 7, 11, 13, 17, 19, 23⟩
def env (_ : String) := 0
def inputs : List Key := [(.data, 0), (.data, 1)]
def ops : List SysOp := [
  {kind := .requestAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩},
  {kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 0, .ns⟩},
  {kind := .gate1q 0, qubits := [Site.dataAt (.lit 1)], startAt := ⟨.lit 3, .ns⟩},
  {kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)], startAt := ⟨.lit 11, .ns⟩}]
def final : Ledger := ⟨[⟨(.data, 0), 3⟩, ⟨(.data, 1), 6⟩], 3, 11⟩
def reordered : Ledger := { final with live := final.live.reverse }

theorem reference : run timing env ops (initial inputs) = some final := by decide +kernel

theorem reordered_run : run timing env ops (initial inputs.reverse) = some reordered := by
  apply ClosedLifetimeReordering.run (inputs := inputs.reverse) reference
  · exact ⟨by decide +kernel, by decide +kernel, rfl⟩
  · exact ⟨by decide +kernel, rfl, rfl⟩
  · intro op member key input
    exact LifetimeSelectionReturn.private_data 2 (by decide +kernel)
      op member key (by change key ∈ inputs; exact List.mem_reverse.mp input)
  · rfl
  · rfl
  · decide +kernel

theorem false_peak_rejected :
    run timing env ops (initial inputs.reverse) ≠ some { reordered with peak := 2 } := by
  rw [reordered_run]
  decide +kernel

theorem premature_release_rejected : run timing env [ops[0],
    {kind := .releaseAncilla (.lit 1), qubits := [Site.ancAt (.lit 0)],
      startAt := ⟨.lit 10, .ns⟩}] (initial inputs) = none := by decide +kernel

#verify_clean reference
#verify_clean reordered_run
#verify_clean false_peak_rejected
#verify_clean premature_release_rejected
end FormalRV.QParamSpecSys.LifetimeReuseTests
