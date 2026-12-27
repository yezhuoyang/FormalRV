import FormalRV.Compile.Source.SourceComposition
import FormalRV.Compile.Execution.Dynamic.DynamicReplayProducer

/-!
# Source composition derivations produced by AST traversal

This module constructs source composition receipts by traversing the actual source AST. Intermediate
cursors (`Prefix`) and loop summaries (`Iterations`, `iterations`) are computed, not arguments to this
traversal; `body`, `certify` and `certifyAll` build the `Certificate`, and `Certificate.replay` gives
its replay. The independent atom checker validates each emitted leaf. This is a checked construction;
the module does not prove that every successful OCaml lowering is accepted by it.
-/

namespace FormalRV.Compile.SourceDerivationProducer

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (CodeBlock)
open GuardedPreparationCursor (Cursor)
open GuardedTargetExecution (Action)
open SourceComposition (Derivation)

structure Prefix (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) (before : List Cursor) (input : List Action) where
  after : List Cursor
  consumed : List Action
  rest : List Action
  coverage : input = consumed ++ rest
  derivation : Derivation code decls gadgets fuel ctx program before consumed after

/-- A loop result retains its computed entry cursor at every offset. No iteration invariant
or body derivation is supplied by the caller of `iterations`. -/
structure Iterations (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (contexts : Nat → Instrument.Context)
    (body : QParamPPMAST) (start count : Nat) (before : List Cursor)
    (input : List Action) where
  cursors : Nat → List Cursor
  actions : Nat → List Action
  rest : List Action
  initial : cursors 0 = before
  coverage : input = ((List.range count).map actions).flatten ++ rest
  steps : ∀ i < count, Derivation code decls gadgets fuel (contexts (start + i)) body
    (cursors i) (actions i) (cursors (i + 1))

variable {code : CodeBlock}

def iterations (step : ∀ ctx before input,
    Option (Prefix code decls gadgets fuel ctx body before input))
    (contexts : Nat → Instrument.Context) (start count : Nat) (before : List Cursor)
    (input : List Action) :
    Option (Iterations code decls gadgets fuel contexts body start count before input) :=
  match count with
  | 0 => some ⟨fun _ ↦ before, fun _ ↦ [], input, rfl, rfl, by intros; omega⟩
  | count + 1 => do
      let head ← step (contexts start) before input
      let tail ← iterations step contexts (start + 1) count head.after head.rest
      let cursors : Nat → List Cursor := fun i ↦ match i with
        | 0 => before
        | i + 1 => tail.cursors i
      let actions : Nat → List Action := fun i ↦ match i with
        | 0 => head.consumed
        | i + 1 => tail.actions i
      return ⟨cursors, actions, tail.rest, rfl, by
        exact head.coverage.trans
          ((congrArg (List.append head.consumed) tail.coverage).trans (by
            simp [actions, List.range_succ_eq_map, List.map_map, List.append_assoc,
              Function.comp_def])), by
        intro i hi
        cases i with
        | zero => simpa [cursors, actions, tail.initial] using! head.derivation
        | succ i =>
            simpa [cursors, actions, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using!
              tail.steps i (by omega)⟩

private def leaf (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) (isLeaf : Instrument.IsLeaf program)
    (before : List Cursor) (input : List Action) :
    Option (Prefix code decls gadgets fuel ctx program before input) :=
  match input with
  | .atom target :: rest => do
      let checked ← DynamicPreparationMatch.checkAtoms code decls (.leaf ctx program) target before
      return ⟨checked.val, [.atom target], rest, rfl, .leaf isLeaf checked.property⟩
  | _ => none

abbrev Calls (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) :=
  ∀ ctx name args placement before input,
    Option (Prefix code decls gadgets fuel ctx (.call name args placement) before input)

def body (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (calls : Calls code decls gadgets fuel)
    (ctx : Instrument.Context) (program : QParamPPMAST)
    (before : List Cursor) (input : List Action) :
    Option (Prefix code decls gadgets fuel ctx program before input) :=
  match program with
  | .nop => some ⟨before, [], input, rfl, .nop⟩
  | .app first second => do
      let left ← body code decls gadgets fuel calls ctx first before input
      let right ← body code decls gadgets fuel calls ctx second left.after left.rest
      return ⟨right.after, left.consumed ++ right.consumed, right.rest,
        left.coverage.trans ((congrArg (List.append left.consumed) right.coverage).trans
          (List.append_assoc _ _ _).symm), .seq left.derivation right.derivation⟩
  | .embed off inside => do
      let result ← body code decls gadgets fuel calls (ctx.embedded off) inside before input
      return ⟨result.after, result.consumed, result.rest, result.coverage,
        .embed result.derivation⟩
  | .ite pred first second =>
      if selected : pred.eval ctx.env ctx.aenv = true then do
        let result ← body code decls gadgets fuel calls ctx first before input
        return ⟨result.after, result.consumed, result.rest, result.coverage,
          .iteTrue selected result.derivation⟩
      else do
        let result ← body code decls gadgets fuel calls ctx second before input
        return ⟨result.after, result.consumed, result.rest, result.coverage,
          .iteFalse (Bool.eq_false_iff.mpr selected) result.derivation⟩
  | .forRange name lo hi inside => do
      let result ← iterations (body code decls gadgets fuel calls · inside)
        (fun i ↦ { ctx with env := (name, ctx.index lo + i) :: ctx.env })
        0 (ctx.index hi - ctx.index lo) before input
      return ⟨result.cursors (ctx.index hi - ctx.index lo),
        ((List.range (ctx.index hi - ctx.index lo)).map result.actions).flatten,
        result.rest, result.coverage, by
          simpa only [result.initial] using!
            (Derivation.range result.cursors result.actions (fun i hi ↦ by
              simpa only [Nat.zero_add] using! result.steps i hi))⟩
  | .forRangeH name lo hi inside => do
      let result ← iterations (body code decls gadgets fuel calls · inside)
        (fun i ↦ { ctx with env := (name, ctx.index lo + i) :: ctx.env })
        0 (ctx.index hi - ctx.index lo) before input
      return ⟨result.cursors (ctx.index hi - ctx.index lo),
        ((List.range (ctx.index hi - ctx.index lo)).map result.actions).flatten,
        result.rest, result.coverage, by
          simpa only [result.initial] using!
            (Derivation.rangeH (Derivation.range result.cursors result.actions (fun i hi ↦ by
              simpa only [Nat.zero_add] using! result.steps i hi)))⟩
  | .forRangeDown name hi inside => do
      let result ← iterations (body code decls gadgets fuel calls · inside)
        (fun i ↦ { ctx with env := (name, ctx.index hi - 1 - i) :: ctx.env })
        0 (ctx.index hi) before input
      return ⟨result.cursors (ctx.index hi),
        ((List.range (ctx.index hi)).map result.actions).flatten,
        result.rest, result.coverage, by
          simpa only [result.initial] using!
            (Derivation.descending result.cursors result.actions (fun i hi ↦ by
              simpa only [Nat.zero_add] using! result.steps i hi))⟩
  | .call name args placement => calls ctx name args placement before input
  | .cond site inside =>
      match input with
      | .guard [pair] target :: rest => do
          if selected : ∀ c ∈ before,
              c.records.lookup site.reg (ctx.index site.idx) = some pair then
            let result ← body code decls gadgets fuel calls ctx inside before
              (DynamicPreparationMatch.spine target)
            if complete : result.rest = [] then
              have shape : DynamicPreparationMatch.spine target = result.consumed := by
                simpa only [complete, List.append_nil] using! result.coverage
              return ⟨result.after ++ before.map (fun c ↦ DynamicPreparationMatch.reserve c
                (GuardedExecutionSimulation.reservations target)), [.guard [pair] target], rest,
                rfl, .guard (by simpa only [shape] using! result.derivation) selected⟩
            else none
          else none
      | .atom target :: rest =>
          match inside with
          | .frameP factors => do
              let checked ← DynamicPreparationMatch.checkAtoms code decls
                (.guard ctx site (.leaf ctx (.frameP factors))) target before
              return ⟨checked.val, [.atom target], rest, rfl,
                .conditionalFrame checked.property⟩
          | _ => none
      | _ => none
  | .gate g => leaf code decls gadgets fuel ctx (.gate g) trivial before input
  | .rot r => leaf code decls gadgets fuel ctx (.rot r) trivial before input
  | .meas q c => leaf code decls gadgets fuel ctx (.meas q c) trivial before input
  | .measP factors site =>
      leaf code decls gadgets fuel ctx (.measP factors site) trivial before input
  | .frameP factors => leaf code decls gadgets fuel ctx (.frameP factors) trivial before input
  | .frameC factors => leaf code decls gadgets fuel ctx (.frameC factors) trivial before input
  | .prepMagic species site =>
      leaf code decls gadgets fuel ctx (.prepMagic species site) trivial before input
  | .ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi =>
      leaf code decls gadgets fuel ctx
        (.ppmRot negative factors exponent magic ancLo ancHi bitLo bitHi) trivial before input
  | .parityC binder count source predicate site =>
      leaf code decls gadgets fuel ctx (.parityC binder count source predicate site) trivial
        before input
  -- an executable leaf: the independent atom checker decides (it has no |AutoCCZ> atom yet)
  | .prepAutoCcz site => leaf code decls gadgets fuel ctx (.prepAutoCcz site) trivial before input
  -- Refusal: this producer has no derivation for a negated guard yet
  | .condNot _ _ => none

def certify (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) : (fuel : Nat) → (ctx : Instrument.Context) →
    (program : QParamPPMAST) → (before : List Cursor) → (input : List Action) →
    Option (Prefix code decls gadgets fuel ctx program before input)
  | 0 => body code decls gadgets 0 (fun _ _ _ _ _ _ ↦ none)
  | fuel + 1 => body code decls gadgets (fuel + 1) fun ctx name args placement before input ↦
      match resolved : gadgets.find? (fun g ↦ g.name == name) with
      | none => none
      | some gadget => do
          if arity : gadget.params.length = args.length then
            let result ← certify code decls gadgets fuel (ctx.called gadget args placement)
              gadget.body before input
            return ⟨result.after, result.consumed, result.rest, result.coverage,
              .call resolved arity result.derivation⟩
          else none

structure Certificate (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) (before : List Cursor) (target : Action) where
  after : List Cursor
  derivation : Derivation code decls gadgets fuel ctx program before
    (DynamicPreparationMatch.spine target) after

def certifyAll (code : CodeBlock) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (ctx : Instrument.Context)
    (program : QParamPPMAST) (before : List Cursor) (target : Action) :
    Option (Certificate code decls gadgets fuel ctx program before target) := do
  let result ← certify code decls gadgets fuel ctx program before
    (DynamicPreparationMatch.spine target)
  if complete : result.rest = [] then
    have shape : DynamicPreparationMatch.spine target = result.consumed := by
      simpa only [complete, List.append_nil] using! result.coverage
    return ⟨result.after, by simpa only [shape] using! result.derivation⟩
  else none

theorem Certificate.replay (result : Certificate code decls gadgets fuel ctx program before target)
    (leaf : TargetExecution.Action → TargetExecution.Step P) (state : GuardedObservation.State P) :
    (result.derivation.plan.run leaf state).map GuardedObservation.State.physical =
      GuardedTargetExecution.run leaf target state.physical := by
  rw [result.derivation.plan.erases, DynamicReplay.target_run_spine]

#verify_clean iterations
#verify_clean body
#verify_clean certify
#verify_clean certifyAll
#verify_clean Certificate.replay

end FormalRV.Compile.SourceDerivationProducer
