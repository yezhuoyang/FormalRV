import FormalRV.QParamSpecSys.Certificate.HeaderTiming

/-!
# Authored machine and scoped resource budgets

This module reads authored machine and scoped time and qubit budgets over the strict resource
certificate: `required`, `Budget` (`readBudget`, `Budget.check`, `Budget.sound`), `readFactory` and
`machineBinds`. All fields come from the same source text as QParamSys, and missing or duplicate required
fields fail (`missing_budget_refused`, `duplicate_budget_refused`, `incomplete_factory_refused`). Gadget
budgets use a name prefix; the unprefixed budget belongs to the whole program. Factory implementation
reservations are assumptions, checked against each emitted request. No alternative resource interpreter
or peak calculation is introduced.
-/

namespace FormalRV.QParamSpecSys.AuthoredResourceSpec

open FormalRV.System.SysProg FormalRV.QParamSys.Parser VerifiedResources

/-- Reflect source text through the same loader used by sys_def. Parsing stays in QParamSys. -/
syntax "sys_contract_text " ident " from " str : command

open Lean Lean.Elab.Command in
elab_rules : command
  | `(sys_contract_text $name:ident from $path:str) => do
      let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      elabCommand (← `(def $name : String := $(Lean.quote source)))

/-- Reflect the existing specification reader's output, just as sys_def reflects the system AST.
Parsing is an elaboration boundary; resource theorems below are checked by the kernel. -/
syntax "sys_contract_fields " ident str " from " str : command

open Lean Lean.Elab.Command in
elab_rules : command
  | `(sys_contract_fields $name:ident $kind:str from $path:str) => do
      let source ← liftM (m := IO) (FormalRV.QParamSpec.Core.SourceLoad.loadProg path.getString)
      if kind.getString == "machine" then
        match parseMachineUnits source with
        | .error error => throwError "{error}"
        | .ok _ => pure ()
      if kind.getString == "spec" then
        match parseNamedResourceSpecs source with
        | .error error => throwError "{error}"
        | .ok _ => pure ()
      let fields := parseBlockKV kind.getString source
      liftTermElabM do
        Lean.addAndCompile (.defnDecl {
          name := (← getCurrNamespace) ++ name.getId
          levelParams := []
          type := toTypeExpr (List (String × Nat))
          value := toExpr fields
          hints := .regular 0
          safety := .safe })

/-- An authored field is present exactly once, including an explicitly chosen zero value. -/
def required (fields : List (String × Nat)) (key : String) : Option Nat :=
  match fields.filter (fun field ↦ field.1 == key) with
  | [(_, value)] => some value
  | _ => none

structure Budget where
  qubits : Nat
  runtimeNs : Nat
  deriving DecidableEq, Repr

def readBudget (fields : List (String × Nat)) (scope : String := "") : Option Budget := do
  return ⟨← required fields (scope ++ "peak_qubits_max"),
    ← required fields (scope ++ "runtime_ns_max")⟩

def readFactory (fields : List (String × Nat)) (state : Nat) : Option FactoryFootprint := do
  return {
    state := state
    outputQubits := ← required fields "factory_output_qubits"
    workspaceQubits := ← required fields "factory_workspace_qubits"
    minimumLatencyNs := ← required fields "factory_latency_ns"
    services := {
      gates := ← required fields "factory_gates"
      decoders := ← required fields "factory_decoders"
      classicalBitsPerUs := ← required fields "factory_classical_bits_us"
      routedQubitsPerUs := ← required fields "factory_routing_qubits_us" } }

/-- Bind the printed physical timings and factory count to the exact header used for admission. -/
def machineBinds (fields : List (String × Nat)) (file : SysFile) (timing : SysParams)
    (supply : MachineContract.Supply) : Bool :=
  decide (MachineContract.supplyOf fields = .ok supply) &&
    decide (HeaderTiming.read file.header = some timing) &&
    file.header.cycleNs.isNone &&
    !fields.any (fun field ↦ field.1 == "cycle_ns" || field.1 == "factory_tiles") &&
    file.header.factories == some supply.factories &&
    [("gate1q_ns", timing.gate1qNs), ("gate2q_ns", timing.gate2qNs),
      ("measure_ns", timing.measureNs), ("reset_ns", timing.resetNs),
      ("route_latency_ns", timing.routeLatencyNs),
      ("decoder_latency_ns", timing.decoderLatencyNs),
      ("magic_state_latency_ns", timing.magicLatencyNs),
      ("pauli_frame_update_ns", timing.frameUpdateNs)].all
        (fun field ↦ required fields field.1 == some field.2)

/-- This checks the certified lifetime peak and every actual operation's completion. -/
def Budget.check (budget : Budget) {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program) : Bool :=
  decide (certificate.ledger.peak ≤ budget.qubits) &&
    (MachineContract.traceWindows timing env certificate.ops).all
      (fun window ↦ decide (window.2.1 ≤ budget.runtimeNs))

theorem Budget.sound (budget : Budget) {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : Certificate timing env supply factories dataWidth program)
    (accepted : budget.check certificate = true) :
    certificate.ledger.peak ≤ budget.qubits ∧
      ∀ window ∈ MachineContract.traceWindows timing env certificate.ops,
        window.2.1 ≤ budget.runtimeNs := by
  simpa only [Budget.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using! accepted

theorem missing_budget_refused : readBudget [] = none := by decide +kernel

theorem duplicate_budget_refused :
    readBudget [("peak_qubits_max", 3), ("peak_qubits_max", 4), ("runtime_ns_max", 10)] = none := by
  decide +kernel

theorem incomplete_factory_refused : readFactory [("factory_output_qubits", 7)] 0 = none := by
  decide +kernel

#verify_clean Budget.sound
#verify_clean missing_budget_refused
#verify_clean duplicate_budget_refused
#verify_clean incomplete_factory_refused

end FormalRV.QParamSpecSys.AuthoredResourceSpec
