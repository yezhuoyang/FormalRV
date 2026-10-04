import FormalRV.QParamSpecSys.CallExecution.LifetimeSelectionAssembly

/-! Returned lease order is private bookkeeping. Returning an earlier readiness time or
discarding the actual peak is forbidden even when every qubit identity is unchanged. -/
namespace FormalRV.QParamSpecSys.LifetimeSelectionResult.Tests
open FormalRV.System.SysProg Lifetimes LifetimeSelection LifetimeLeaseRefinement
set_option autoImplicit false
set_option Elab.async false

private def timing : SysParams := ⟨7, 17, 23, 11, 31, 43, 59, 2⟩
private def env : String → Nat := fun _ ↦ 0
private def before := initial [(Reg.data, 1), (.data, 0)]
private def op : SysOp :=
  { kind := .gate1q 0, qubits := [Site.dataAt (.lit 0)], startAt := ⟨.lit 3, .ns⟩ }
private def after : Ledger := ⟨[⟨(.data, 1), 0⟩, ⟨(.data, 0), 10⟩], 2, 3⟩

theorem executed : run timing env [op] before = some after := by decide +kernel

theorem returned_order_is_private : Derivation timing env [op] before after := by
  lifetime_by_selection

theorem earlier_readiness_refused : ¬Derivation timing env [op] before
    {after with live := [⟨(.data, 1), 0⟩, ⟨(.data, 0), 9⟩]} := by
  intro claimed
  obtain ⟨result, ran, same⟩ := exists_run claimed
  have equal := Option.some.inj (executed.symm.trans ran)
  subst result
  have present : (⟨(.data, 0), 10⟩ : Lease) ∈ after.live := by decide
  have invalid := same.live.mem_iff.mp present
  have absent : (⟨(.data, 0), 10⟩ : Lease) ∉
      ([⟨(.data, 1), 0⟩, ⟨(.data, 0), 9⟩] : List Lease) := by decide
  exact absent invalid

theorem erased_peak_refused : ¬Derivation timing env [op] before {after with peak := 1} := by
  intro claimed
  obtain ⟨result, ran, same⟩ := exists_run claimed
  have equal := Option.some.inj (executed.symm.trans ran)
  subst result
  have impossible : 2 = 1 := same.peak
  omega

#verify_clean executed
#verify_clean returned_order_is_private
#verify_clean earlier_readiness_refused
#verify_clean erased_peak_refused
end FormalRV.QParamSpecSys.LifetimeSelectionResult.Tests
