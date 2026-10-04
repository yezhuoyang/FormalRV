import FormalRV.QParamSpecSys.Instrument.SystemInstrumentTrace
import FormalRV.QParamSpecSys.Composition.ExecutionComposition

/-! Conservative branch languages for the actual executor. A guard contributes either its
whole selected body or the empty trace, never a union of returned capabilities. Languages are
predicates, so a callee can export a quantified local contract without enumerating its paths.
Resource certificates still use the canonical allocation, protocol and machine checkers.
This module does not by itself check selector services or their dependency floors. -/
namespace FormalRV.QParamSpecSys.SystemInstrumentPaths

open FormalRV.System.SysProg FormalRV.QParamPPM.Instrument
open SystemInstrument SystemInstrumentTrace SystemInstrumentConservation
set_option autoImplicit false
variable {α : Type*}

abbrev Language := List Event → Prop
abbrev CallLanguages := String → List Nat → Nat → Language

def empty : Language := fun events ↦ events = []

def append (left right : Language) : Language := fun events ↦
  ∃ a b, left a ∧ right b ∧ events = a ++ b

def trips (body : Nat → Language) : List Nat → Language
  | [] => empty
  | i :: indices => append (body i) (trips body indices)

def paths (calls : CallLanguages) (env : Environment) (offset : Nat) : SysProg → Language
  | .skip => empty
  | .op op => fun events ↦ events = [⟨env, offset, op⟩]
  | .seq a b => append (paths calls env offset a) (paths calls env offset b)
  | .guard _ body => fun events ↦ events = [] ∨ paths calls env offset body events
  | .forRange name lo hi period body =>
      trips (fun j ↦ paths calls (SystemInstrument.bind env name (lo.eval env + j))
        (offset + j * period.toNs env) body) (List.range (hi.eval env - lo.eval env))
  | .call name args start => calls name (args.map (fun arg ↦ arg.eval env))
      (offset + start.toNs env)

/-- Every successful output extends the input history by one permitted local trace.
Actual quantum states and classical records are retained, including zero-weight outcomes. -/
def Produces (allowed : Language) (step : Step (α × List Event)) : Prop :=
  ∀ state outputs, step state = .ok outputs → ∀ next ∈ outputs,
    ∃ delta, allowed delta ∧ next.quantum.2 = state.quantum.2 ++ delta

theorem pure_produces : Produces (α := α) empty pureStep := by
  intro state outputs success next member
  cases success
  simp only [List.mem_singleton] at member
  subst next
  exact ⟨[], rfl, (List.append_nil _).symm⟩

theorem leaf_produces (original : Leaf α) (env : Environment) (offset : Nat) (op : SysOp) :
    Produces (fun events ↦ events = [⟨env, offset, op⟩]) (leaf original env offset op) := by
  intro state outputs success next member
  unfold leaf record at success
  cases result : original env offset op (SystemInstrumentTransport.stateMap Prod.fst state) with
  | error reason => simp [result] at success
  | ok branches =>
      simp only [result, Except.ok.injEq] at success
      subst outputs
      obtain ⟨branch, _, rfl⟩ := List.mem_map.mp member
      exact ⟨_, rfl, rfl⟩

theorem collect_member (step : Step α) (inputs outputs : List (State α))
    (success : collect step inputs = .ok outputs) (next : State α) (member : next ∈ outputs) :
    ∃ before ∈ inputs, ∃ after, step before = .ok after ∧ next ∈ after := by
  induction inputs generalizing outputs with
  | nil => cases success; cases member
  | cons head tail ih =>
      cases first : step head with
      | error reason => simp [collect, first] at success
      | ok headOut =>
          cases rest : collect step tail with
          | error reason => simp [collect, first, rest] at success
          | ok tailOut =>
              simp only [collect, first, rest, Except.ok.injEq] at success
              subst outputs
              rcases List.mem_append.mp member with chosen | chosen
              · exact ⟨head, by simp, headOut, first, chosen⟩
              · obtain ⟨before, found, after, ran, foundNext⟩ := ih tailOut rest chosen
                exact ⟨before, by simp [found], after, ran, foundNext⟩

theorem sequence_produces {left right : Language} {a b : Step (α × List Event)}
    (first : Produces left a) (second : Produces right b) :
    Produces (append left right) (fun state ↦ follow (a state) b) := by
  intro state outputs success next member
  cases middle : a state with
  | error reason => simp [middle, follow] at success
  | ok states =>
      have rest : collect b states = .ok outputs := by simpa [middle, follow] using success
      obtain ⟨before, found, after, ran, foundNext⟩ :=
        collect_member b states outputs rest next member
      obtain ⟨a, allowedA, traceA⟩ := first state states middle before found
      obtain ⟨b, allowedB, traceB⟩ := second before after ran next foundNext
      exact ⟨a ++ b, ⟨a, b, allowedA, allowedB, rfl⟩,
        by rw [traceB, traceA, List.append_assoc]⟩

theorem produces_mono {left right : Language} {step : Step (α × List Event)}
    (proof : Produces left step) (included : ∀ events, left events → right events) :
    Produces right step := by
  intro state outputs success next member
  obtain ⟨delta, allowed, same⟩ := proof state outputs success next member
  exact ⟨delta, included delta allowed, same⟩

/-- Existing verified gadget summaries export a path contract without reopening their bodies.
Only the summary's local delta is inspected; arbitrary caller history is preserved. -/
theorem summary_produces {allowed : Language} {step : Step (α × List Event)}
    (summary : State α → List (State (α × List Event)))
    (contract : SystemInstrumentSummary.Realizes step (exportSummary summary))
    (permitted : ∀ state next, next ∈ summary state → allowed next.quantum.2) :
    Produces allowed step := by
  intro state outputs success next member
  rw [contract state] at success
  cases success
  obtain ⟨branch, found, rfl⟩ := List.mem_map.mp member
  exact ⟨branch.quantum.2, permitted _ branch found, rfl⟩

theorem trips_produce (body : Nat → Step (α × List Event)) (allowed : Nat → Language)
    (indices : List Nat) (contracts : ∀ i ∈ indices, Produces (allowed i) (body i)) :
    Produces (trips allowed indices) (runIndices body indices) := by
  induction indices with
  | nil => exact pure_produces
  | cons i indices ih =>
      exact sequence_produces (contracts i (by simp))
        (ih (fun j member ↦ contracts j (by simp [member])))

/-- Structural proof for all source constructors; call summaries stay opaque at the caller. -/
theorem run_produces (original : Leaf α) (calls : Calls (α × List Event))
    (allowed : CallLanguages) (contracts : ∀ name args start,
      Produces (allowed name args start) (calls name args start))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Produces (paths allowed env offset program) (run (leaf original) calls env offset program) := by
  induction program generalizing env offset with
  | skip => exact pure_produces
  | op op => exact leaf_produces original env offset op
  | seq a b ia ib => exact sequence_produces (ia env offset) (ib env offset)
  | guard bands body ih =>
      intro state outputs success next member
      simp only [run] at success
      split at success
      · exact produces_mono (ih env offset) (fun _ h ↦ Or.inr h)
          state outputs success next member
      · exact produces_mono pure_produces (fun _ h ↦ Or.inl h)
          state outputs success next member
  | forRange name lo hi period body ih =>
      exact trips_produce _ _ _ (fun j _ ↦ ih _ _)
  | call name args start => exact contracts name _ _

theorem execute_produces (original : Leaf α) (gadgets : List SysGadget)
    (globals : Materialize.Bindings) (fuel : Nat) (allowed : CallLanguages)
    (contracts : ∀ name args start, Produces (allowed name args start)
      (dispatch (leaf original) gadgets globals fuel name args start))
    (env : Environment) (offset : Nat) (program : SysProg) :
    Produces (paths allowed env offset program)
      (execute (leaf original) gadgets globals fuel env offset program) := by
  rw [execute_eq_run_dispatch]
  exact run_produces original _ allowed contracts env offset program

/-- A successful execution has a source path, independently of any resource certificate.
Failure equality alone cannot supply the required output list. -/
theorem actual_path (original : Leaf α) (calls : Calls (α × List Event))
    (allowed : CallLanguages) (contracts : ∀ name args start,
      Produces (allowed name args start) (calls name args start))
    (env : Environment) (offset : Nat) (program : SysProg) (state : State α)
    (outputs : List (State (α × List Event)))
    (success : run (leaf original) calls env offset program (attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, paths allowed env offset program next.quantum.2 := by
  intro next member
  obtain ⟨delta, permitted, same⟩ :=
    run_produces original calls allowed contracts env offset program _ _ success next member
  simpa only [attach, List.nil_append] using same ▸ permitted

/-- Exact scoped reification uses the existing scalar closure check and canonical substitution.
No opcode, operand, record, workspace, consumption field or scope offset may be dropped. -/
inductive Reifies : List Event → List SysOp → Prop where
  | nil : Reifies [] []
  | cons {bindings : Materialize.Bindings} {offset : Nat} {op : SysOp}
      {events : List Event} {ops : List SysOp}
      (closed : Materialize.opClosed bindings op = true) (rest : Reifies events ops) :
      Reifies (⟨Materialize.envOf bindings, offset, op⟩ :: events)
        (Materialize.instantiateOp bindings offset op :: ops)

theorem reifies_append {a b : List Event} {left right : List SysOp}
    (first : Reifies a left) (second : Reifies b right) :
    Reifies (a ++ b) (left ++ right) := by
  induction first with
  | nil => exact second
  | cons closed rest ih => exact .cons closed ih

theorem reifies_map (bindings : Materialize.Bindings) (offset : Nat) (ops : List SysOp)
    (closed : ops.all (Materialize.opClosed bindings) = true) :
    Reifies (ops.map (fun op ↦ ⟨Materialize.envOf bindings, offset, op⟩))
      (ops.map (Materialize.instantiateOp bindings offset)) := by
  induction ops with
  | nil => exact .nil
  | cons op ops ih =>
      simp only [List.all_cons, Bool.and_eq_true] at closed
      exact .cons closed.1 (ih closed.2)

/-- Each source path has its own canonical return state and complete machine certificate.
This is a family of local proof obligations, not a claim that a branch union is executable. -/
def ResourceFamily (timing : SysParams) (env : Environment) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (dataWidth : Nat)
    (allowed : Language) : Prop :=
  ∀ events, allowed events → ∃ ops, Reifies events ops ∧
    Nonempty (VerifiedResources.Certificate timing env supply factories dataWidth
      (Materialize.asProgram ops))

/-- An opaque branch implementation returns its exact canonical states. Private resources
and record history stay owned by this local proof until explicitly exported to a continuation. -/
structure LocalImplementation (timing : SysParams) (env : Environment)
    (memory : Lifetimes.Ledger) (protocol : Protocol.State) (bound : Nat)
    (events : List Event) where
  ops : List SysOp
  reifies : Reifies events ops
  execution : ExecutionComposition.Certificate timing env ops memory protocol bound

/-- The continuation is checked at the selected branch's actual return, never a branch union.
This constructor composes existing local proofs without replaying either implementation. -/
def LocalImplementation.thenDo {timing : SysParams} {env : Environment}
    {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}
    {a b : List Event} (first : LocalImplementation timing env memory protocol bound a)
    (second : LocalImplementation timing env first.execution.memoryAfter
      first.execution.protocolAfter bound b) :
    LocalImplementation timing env memory protocol bound (a ++ b) where
  ops := first.ops ++ second.ops
  reifies := reifies_append first.reifies second.reifies
  execution := ExecutionComposition.sequential first.execution second.execution

theorem exact_continuation_return {timing : SysParams} {env : Environment}
    {memory : Lifetimes.Ledger} {protocol : Protocol.State} {bound : Nat}
    {a b : List Event} (first : LocalImplementation timing env memory protocol bound a)
    (second : LocalImplementation timing env first.execution.memoryAfter
      first.execution.protocolAfter bound b) :
    (first.thenDo second).execution.memoryAfter = second.execution.memoryAfter ∧
      (first.thenDo second).execution.protocolAfter = second.execution.protocolAfter := ⟨rfl, rfl⟩

theorem actual_resources (original : Leaf α) (calls : Calls (α × List Event))
    (allowed : CallLanguages) (contracts : ∀ name args start,
      Produces (allowed name args start) (calls name args start))
    (env : Environment) (offset : Nat) (program : SysProg) (state : State α)
    (timing : SysParams) (supply : MachineContract.Supply)
    (factories : List VerifiedResources.FactoryFootprint) (dataWidth : Nat)
    (resources : ResourceFamily timing env supply factories dataWidth
      (paths allowed env offset program))
    (outputs : List (State (α × List Event)))
    (success : run (leaf original) calls env offset program (attach [] state) = .ok outputs) :
    ∀ next ∈ outputs, ∃ ops, Reifies next.quantum.2 ops ∧
      Nonempty (VerifiedResources.Certificate timing env supply factories dataWidth
        (Materialize.asProgram ops)) := by
  intro next member
  exact resources _ (actual_path original calls allowed contracts env offset program
    state outputs success next member)

#verify_clean pure_produces
#verify_clean leaf_produces
#verify_clean collect_member
#verify_clean sequence_produces
#verify_clean produces_mono
#verify_clean summary_produces
#verify_clean trips_produce
#verify_clean run_produces
#verify_clean execute_produces
#verify_clean actual_path
#verify_clean reifies_append
#verify_clean reifies_map
#verify_clean actual_resources
#verify_clean LocalImplementation.thenDo
#verify_clean exact_continuation_return
end FormalRV.QParamSpecSys.SystemInstrumentPaths
