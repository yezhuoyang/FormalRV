import FormalRV.Compile.System.Physical.SystemNativeAgreement
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentSequence

/-! Successful opaque functional contracts for the existing structured executor. Summaries
return explicit branch lists; an error cannot realize a summary. Caller replacement reuses
the existing scoped transport rule, including its quantified loop and guard obligations. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentSummary

set_option autoImplicit false

open FormalRV.QParamPPM.Instrument FormalRV.System.SysProg SystemInstrument
open SystemInstrumentTransport SystemInstrumentConservation

variable {α : Type*}

abbrev Summary (α : Type*) := State α → List (State α)

def asStep (summary : Summary α) : Step α := fun state ↦ .ok (summary state)

def Realizes (step : Step α) (summary : Summary α) : Prop :=
  ∀ state, step state = .ok (summary state)

theorem error_not_realizes (reason : Error) (summary : Summary α) (state : State α) :
    ¬ Realizes (fun _ ↦ .error reason) summary := by
  intro proof
  cases proof state

theorem transports {step : Step α} {summary : Summary α} (proof : Realizes step summary) :
    Transports id step (asStep summary) := by
  intro state
  rw [FormalRV.Compile.SystemNativeAgreement.result_id, proof]
  rfl

theorem succeeds {step : Step α} {summary : Summary α} (proof : Realizes step summary) :
    SystemInstrumentSequence.Succeeds step := fun state ↦ ⟨summary state, proof state⟩

theorem collect_summary (summary : Summary α) (states : List (State α)) :
    collect (asStep summary) states = .ok (states.flatMap summary) := by
  induction states with
  | nil => rfl
  | cons state states ih => simp only [collect, asStep, ih, List.flatMap_cons]

theorem dispatch_realizes (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (name : String) (args : List Nat)
    (offset : Nat) (gadget : SysGadget) (summary : Summary α)
    (found : gadgets.find? (fun candidate ↦ candidate.name == name) = some gadget)
    (arity : args.length = gadget.formals.length)
    (child : Realizes (execute leaf gadgets globals fuel
      (Materialize.envOf (gadget.formals.zip args ++ globals)) offset gadget.body) summary) :
    Realizes (dispatch leaf gadgets globals (fuel + 1) name args offset) summary := by
  simpa [dispatch, execute, run, Time.toNs, nexpr_eval,
    List.map_map, Function.comp_def, found, arity] using child

theorem execute_using (leaf : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (env : Environment) (offset : Nat)
    (program : SysProg) (summaries : String → List Nat → Nat → Summary α)
    (contracts : Requirements id leaf leaf (dispatch leaf gadgets globals fuel)
      (fun name args start ↦ asStep (summaries name args start)) env offset program) :
    execute leaf gadgets globals fuel env offset program =
      run leaf (fun name args start ↦ asStep (summaries name args start)) env offset program := by
  rw [execute_eq_run_dispatch]
  funext state
  have proof := run_scoped id leaf leaf _ _ env offset program contracts state
  rw [FormalRV.Compile.SystemNativeAgreement.result_id] at proof
  exact proof

#verify_clean error_not_realizes
#verify_clean transports
#verify_clean succeeds
#verify_clean collect_summary
#verify_clean dispatch_realizes
#verify_clean execute_using

end FormalRV.QParamSpecSys.SystemInstrumentSummary
