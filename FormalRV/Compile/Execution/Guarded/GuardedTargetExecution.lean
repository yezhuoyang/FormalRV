import FormalRV.Compile.Execution.TargetExecution

/-!
# Hierarchical execution view of emitted QEC

This module gives an independent hierarchical execution view of emitted QEC (`expand`, `run`,
`denote`). Ordinary atoms are decoded by the published flat target interpreter (`atomic_protocol`).
Runtime block guards retain their selectors and full bodies; their predicate is evaluated once on
entry (`run_guard_false`, `run_guard_true`, `run_single_guard`). Loops and calls expand only in this
proof view. Expansion conservatively validates both branches, while execution visits only the
selected one.
-/

namespace FormalRV.Compile.GuardedTargetExecution

open FormalRV.QParamQEC.Syntax
open TranslationValidation

inductive Action where
  | skip
  | atom (instruction : TargetExecution.Action)
  | seq (first second : Action)
  | guard (selectors : List TargetExecution.Pair) (body : Action)

def sequence : List Action → Action
  | [] => .skip
  | action :: rest => .seq action (sequence rest)

def ofList (actions : List TargetExecution.Action) : Action := sequence (actions.map Action.atom)

/-- All syntactic atoms, including the body of a guard whose runtime predicate may be false. -/
def atoms : Action → List TargetExecution.Action
  | .skip => []
  | .atom action => [action]
  | .seq first second => atoms first ++ atoms second
  | .guard _ body => atoms body

def run (leaf : TargetExecution.Action → TargetExecution.Step α) : Action → TargetExecution.Step α
  | .skip, state => [state]
  | .atom action, state => leaf action state
  | .seq first second, state => (run leaf first state).flatMap (run leaf second)
  | .guard selectors body, state =>
      if selectors.all state.outcomes then run leaf body state else [state]

/-- An atomic chunk is interpreted by the existing independent QEC decoder. -/
def atomic (ctx : TargetExecution.Context) (input : List Prog) : Except String Action := do
  let instructions ← TargetExecution.expand [] 3 0 ctx input
  let [instruction] := instructions | throw "guarded execution: expected exactly one target atom"
  return .atom instruction

def expand (gadgets : List Gadget) : Nat → Nat → TargetExecution.Context → List Prog →
    Except String Action
  | 0, _, _, _ => .error "guarded execution: target syntax-depth budget exhausted"
  | budget + 1, fuel, ctx, input => do
      match input with
      | [] => return .skip
      | _ =>
          match readPrefix input with
          | some (protocol, rest) =>
              let head ← atomic ctx protocol.instructions
              return .seq head (← expand gadgets budget fuel ctx rest)
          | none =>
              match input with
              | .guard selectors body :: rest =>
                  let pairs ← selectors.mapM ctx.selector
                  let inside ← expand gadgets budget fuel ctx body.spine
                  return .seq (.guard pairs inside) (← expand gadgets budget fuel ctx rest)
              | .forRange loopVar lo hi body :: rest =>
                  let lower := ctx.environment.eval lo
                  let upper := ctx.environment.eval hi
                  let bodies ← (List.range (upper - lower)).mapM fun offset ↦
                    expand gadgets budget fuel { ctx with environment := { ctx.environment with
                      vars := (loopVar, lower + offset) :: ctx.environment.vars } } body.spine
                  return .seq (sequence bodies) (← expand gadgets budget fuel ctx rest)
              | .call name args :: rest =>
                  match fuel with
                  | 0 => throw "guarded execution: target call-depth budget exhausted"
                  | fuel + 1 =>
                      let (inside, gadget) ← TargetExecution.called gadgets ctx name args
                      let body ← expand gadgets budget fuel inside gadget.gbody.spine
                      return .seq body (← expand gadgets budget (fuel + 1) ctx rest)
              | .stmt (.alloc .logical band) :: .stmt delivery :: rest =>
                  let head ← atomic ctx [.stmt (.alloc .logical band), .stmt delivery]
                  return .seq head (← expand gadgets budget fuel ctx rest)
              | .stmt instruction :: rest =>
                  let head ← atomic ctx [.stmt instruction]
                  return .seq head (← expand gadgets budget fuel ctx rest)
              | _ => throw "guarded execution: unsupported target tree"

def denote (leaf : TargetExecution.Action → TargetExecution.Step α) (gadgets : List Gadget)
    (budget fuel : Nat) (ctx : TargetExecution.Context) (program : Prog)
    (state : TargetExecution.State α) : Except String (List (TargetExecution.State α)) :=
  (expand gadgets budget fuel ctx program.spine).map (fun action ↦ run leaf action state)

theorem run_guard_false (leaf : TargetExecution.Action → TargetExecution.Step α)
    (selectors : List TargetExecution.Pair) (body : Action) (state : TargetExecution.State α)
    (h : selectors.all state.outcomes = false) :
    run leaf (.guard selectors body) state = [state] := by simp [run, h]

theorem run_guard_true (leaf : TargetExecution.Action → TargetExecution.Step α)
    (selectors : List TargetExecution.Pair) (body : Action) (state : TargetExecution.State α)
    (h : selectors.all state.outcomes = true) :
    run leaf (.guard selectors body) state = run leaf body state := by simp [run, h]

/-- Changes to records in the body do not re-evaluate its entry predicate. -/
theorem run_single_guard (leaf : TargetExecution.Action → TargetExecution.Step α)
    (pair : TargetExecution.Pair) (body : Action) (state : TargetExecution.State α) :
    run leaf (.guard [pair] body) state =
      if state.outcomes pair then run leaf body state else [state] := by simp [run]

theorem run_ofList (leaf : TargetExecution.Action → TargetExecution.Step α)
    (instructions : List TargetExecution.Action) (state : TargetExecution.State α) :
    run leaf (ofList instructions) state = TargetExecution.run leaf instructions state := by
  induction instructions generalizing state with
  | nil => rfl
  | cons instruction rest ih =>
      simp only [ofList, List.map_cons, sequence, run, TargetExecution.run]
      exact congrArg (List.flatMap · (leaf instruction state)) (funext ih)

theorem atoms_ofList (instructions : List TargetExecution.Action) :
    atoms (ofList instructions) = instructions := by
  induction instructions with
  | nil => rfl
  | cons instruction rest ih =>
      change [instruction] ++ atoms (ofList rest) = instruction :: rest
      rw [ih]
      rfl

/-- The hierarchical measurement atom uses the existing full canonical protocol decoder. -/
theorem atomic_protocol (ctx : TargetExecution.Context) (protocol : Protocol) :
    atomic ctx protocol.instructions =
      .ok (.atom (.measurement ctx.environment
      (ctx.frame.protocol ctx.logicalFamily protocol))) := by
  cases protocol
  rfl

#verify_clean run_guard_false
#verify_clean run_guard_true
#verify_clean run_single_guard
#verify_clean run_ofList
#verify_clean atoms_ofList
#verify_clean atomic_protocol

end FormalRV.Compile.GuardedTargetExecution
