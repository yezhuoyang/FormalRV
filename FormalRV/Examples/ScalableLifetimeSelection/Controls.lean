import FormalRV.Examples.ScalableLifetimeSelection.Selections

/-! Refutations and assembler refusals for wrong readiness, aliasing, peaks and borrowed returns. -/
namespace FormalRV.Examples.ScalableLifetimeSelection.Controls
open FormalRV.System.SysProg FormalRV.QParamSpecSys Lifetimes LifetimeSelection Inputs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
set_option Elab.async false
set_option sys.lifetimeSelection.blockSize 1

def latePreparation : SysParams := { Fast.timing with resetNs := 401 }
def lateGate : SysParams := { Fast.timing with gate1qNs := 41 }

theorem preparation_refused : run latePreparation Fast.program.env Fast.ops (initial []) = none :=
  by decide +kernel

theorem gate_refused : run lateGate Fast.program.env Fast.ops (initial []) = none :=
  by decide +kernel

theorem no_late_preparation (after : Ledger) :
    ¬Derivation latePreparation Fast.program.env Fast.ops (initial []) after := by
  intro checked
  obtain ⟨result, ran, _⟩ := exists_run checked
  rw [preparation_refused] at ran
  contradiction

def aliased : List SysOp := Fast.ops.set 3
  { Fast.ops[3]'(by decide +kernel) with qubits := (Fast.ops[2]'(by decide +kernel)).qubits }

theorem alias_refused : run Fast.timing Fast.program.env aliased (initial []) = none :=
  by decide +kernel

theorem understated_peak :
    ¬Derivation Fast.timing Fast.program.env Fast.ops (initial []) ⟨[], 4, 480⟩ := by
  intro checked
  have bad := closed_run checked rfl
  rw [Selections.fast_exact] at bad
  have wrong := congrArg Ledger.peak (Option.some.inj bad)
  have known : Fast.ledger.peak = 5 := by decide +kernel
  change Fast.ledger.peak = 4 at wrong
  omega

theorem borrowed_cannot_disappear :
    ¬Derivation Borrowed.timing Borrowed.program.env Borrowed.ops
      (initial [(.data, 0), (.data, 1)]) ⟨[], 5, 973⟩ := by
  intro checked
  have bad := closed_run checked rfl
  obtain ⟨result, actual, retained, _⟩ := Selections.borrowed_retained
  rw [bad] at actual
  have equal := Option.some.inj actual
  have sizes := retained.length_eq
  rw [← equal] at sizes
  simp at sizes

example : True := by
  fail_if_success
    have : Derivation latePreparation Fast.program.env Fast.ops (initial []) Fast.ledger := by
      lifetime_by_selection
  trivial

example : True := by
  fail_if_success
    have : Derivation lateGate Fast.program.env Fast.ops (initial []) Fast.ledger := by
      lifetime_by_selection
  trivial

example : True := by
  fail_if_success
    have : Derivation Fast.timing Fast.program.env aliased (initial []) Fast.ledger := by
      lifetime_by_selection
  trivial

example : True := by
  fail_if_success
    have : Derivation Fast.timing Fast.program.env Fast.ops (initial []) ⟨[], 4, 480⟩ := by
      lifetime_by_selection
  trivial

#verify_clean preparation_refused
#verify_clean gate_refused
#verify_clean no_late_preparation
#verify_clean alias_refused
#verify_clean understated_peak
#verify_clean borrowed_cannot_disappear
end FormalRV.Examples.ScalableLifetimeSelection.Controls
