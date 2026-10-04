import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly
import FormalRV.Examples.ScalableLifetimeSelection.Inputs

/-! Exact canonical agreement across releases, distinct machine timings and a live borrowed return.
Block sizes are deliberately small to expose boundary readiness and retained allocation checks.
-/
namespace FormalRV.Examples.ScalableLifetimeSelection.Selections
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes LifetimeSelection Inputs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false
set_option sys.lifetimeSelection.blockSize 2

theorem fast : Derivation Fast.timing Fast.program.env Fast.ops (initial []) Fast.ledger := by
  lifetime_by_selection

theorem fast_exact : run Fast.timing Fast.program.env Fast.ops (initial []) = some Fast.ledger :=
  closed_run fast (by decide +kernel)

theorem slow : Derivation Slow.timing Slow.program.env Slow.ops (initial []) Slow.ledger := by
  lifetime_by_selection

theorem slow_exact : run Slow.timing Slow.program.env Slow.ops (initial []) = some Slow.ledger :=
  closed_run slow (by decide +kernel)

theorem borrowed : Derivation Borrowed.timing Borrowed.program.env Borrowed.ops
    (initial [(.data, 0), (.data, 1)]) Borrowed.ledger := by lifetime_by_selection

theorem borrowed_retained : ∃ final,
    run Borrowed.timing Borrowed.program.env Borrowed.ops
      (initial [(.data, 0), (.data, 1)]) = some final ∧
    final.live.Perm [⟨(.data, 0), 73⟩, ⟨(.data, 1), 0⟩] ∧ final.peak = 5 := by
  obtain ⟨final, ran, same⟩ := exists_run borrowed
  exact ⟨final, ran, same.live, same.peak⟩

set_option sys.lifetimeSelection.blockSize 1 in
theorem fast_single : Derivation Fast.timing Fast.program.env Fast.ops
    (initial []) Fast.ledger := by lifetime_by_selection

set_option sys.lifetimeSelection.blockSize 32 in
theorem fast_whole : Derivation Fast.timing Fast.program.env Fast.ops
    (initial []) Fast.ledger := by lifetime_by_selection

#verify_clean fast
#verify_clean fast_exact
#verify_clean slow
#verify_clean slow_exact
#verify_clean borrowed
#verify_clean borrowed_retained
#verify_clean fast_single
#verify_clean fast_whole
end FormalRV.Examples.ScalableLifetimeSelection.Selections
