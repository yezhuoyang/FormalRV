import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentConservation

/-! Exact execution laws for lexical call reconstruction. Equal evaluated arguments and
absolute starts invoke the same opaque continuation, preserving quantum payloads, records,
branch order and errors. These laws do not replace scalar closure or resource admission.
-/
namespace FormalRV.QParamSpecSys.SystemCallRebinding

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument SystemInstrument
open SystemInstrumentSequence SystemInstrumentConservation

variable {α : Type*}

theorem run_call (leaf : Leaf α) (calls : Calls α) (name : String)
    (left right : Environment) (leftOffset rightOffset : Nat)
    (leftArgs rightArgs : List QEC.Parametric.IdxExpr) (leftTime rightTime : Time)
    (arguments : leftArgs.map (fun arg ↦ arg.eval left) =
      rightArgs.map (fun arg ↦ arg.eval right))
    (started : leftOffset + leftTime.toNs left = rightOffset + rightTime.toNs right) :
    run leaf calls left leftOffset (.call name leftArgs leftTime) =
      run leaf calls right rightOffset (.call name rightArgs rightTime) := by
  funext state
  simp only [run, arguments, started]

theorem singleton_indices (body : Nat → Step α) (index : Nat) :
    runIndices body [index] = body index := by
  funext state
  simp only [runIndices]
  cases body index state <;> simp [follow, collect_pure]

theorem execute_call (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (name : String)
    (left right : Environment) (leftOffset rightOffset : Nat)
    (leftArgs rightArgs : List QEC.Parametric.IdxExpr) (leftTime rightTime : Time)
    (arguments : leftArgs.map (fun arg ↦ arg.eval left) =
      rightArgs.map (fun arg ↦ arg.eval right))
    (started : leftOffset + leftTime.toNs left = rightOffset + rightTime.toNs right) :
    execute leaf gadgets globals fuel left leftOffset (.call name leftArgs leftTime) =
      execute leaf gadgets globals fuel right rightOffset (.call name rightArgs rightTime) := by
  rw [execute_eq_run_dispatch, execute_eq_run_dispatch]
  exact run_call leaf _ name left right leftOffset rightOffset leftArgs rightArgs
    leftTime rightTime arguments started

#verify_clean run_call
#verify_clean singleton_indices
#verify_clean execute_call

end FormalRV.QParamSpecSys.SystemCallRebinding
