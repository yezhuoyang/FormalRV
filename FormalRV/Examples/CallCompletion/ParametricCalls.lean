import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion

/-! A symbolic loop: one source AST, with a return bound at every natural witness. -/
namespace FormalRV.Examples.CallCompletion.ParametricCalls
open FormalRV.System.SysProg FormalRV.QParamSpecSys Materialize SourceCompletion

def waitGadget : SysGadget :=
  ⟨"wait", [], ⟨.lit 1000, .ns⟩, .skip, none⟩

def fields : List (String × Nat) :=
  [("wait_peak_qubits_max", 0), ("wait_runtime_ns_max", 1000)]

def source : SysProg :=
  .forRange "i" (.lit 3) (.add (.lit 3) (.var "n")) ⟨.lit 1000, .ns⟩
    (.call "wait" [] ⟨.lit 100, .ns⟩)

theorem checked (timing : SysParams) (n : Nat) :
    check timing [waitGadget] [("n", n)] fields 4 [] [] 0 source (100 + n * 1000) = true := by
  simp [check, source, waitGadget, fields, AuthoredResourceSpec.readBudget,
    AuthoredResourceSpec.required, exprClosed, bound, envOf, nexpr_eval,
    Time.toNs, start, span, List.all_eq_true]
  intro j member
  omega

theorem trips_expand (n : Nat) (indices : List Nat) :
    Trips [waitGadget] [("n", n)] [] [] 0 "i" 3 1000
      (.call "wait" [] ⟨.lit 100, .ns⟩) indices [] := by
  induction indices with
  | nil => exact .nil
  | cons j js ih =>
      apply Trips.cons (head := []) (tail := []) _ ih
      apply Expands.call (gadget := waitGadget)
      · rfl
      · rfl
      · rfl
      · exact .skip

theorem source_expands (n : Nat) :
    Expands [waitGadget] [("n", n)] [] [] 0 source [] := by
  apply Expands.loop
  · rfl
  · simpa [Time.toNs, nexpr_eval, envOf] using
      trips_expand n (List.range n)

theorem returns_by (timing : SysParams) (n finish : Nat)
    (event : Event timing [waitGadget] [("n", n)] [] 0 source finish) :
    finish ≤ 100 + n * 1000 := check_sound (checked timing n) event

theorem last_return (timing : SysParams) (n : Nat) :
    Event timing [waitGadget] [("n", n + 1)] [] 0 source (100 + (n + 1) * 1000) := by
  have witness : Event timing [waitGadget] [("n", n + 1)] [] 0 source
      ((0 + n * 1000) + 100 + 1000) := by
    apply Event.loop (j := n)
    · simp [nexpr_eval, envOf]
    · exact .callReturn (gadget := waitGadget) rfl
  convert witness using 1
  omega

#verify_clean checked
#verify_clean source_expands
#verify_clean returns_by
#verify_clean last_return
end FormalRV.Examples.CallCompletion.ParametricCalls
