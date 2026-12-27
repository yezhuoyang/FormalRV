import FormalRV.Compile.Execution.Guarded.GuardedObservation
import FormalRV.Compile.Execution.Guarded.GuardedTargetExecution

/-!
# Composition through retained QEC guards

This module composes execution through actual retained QEC guards with branch-local cursor bookkeeping
(`run`, `Derivation`). Erasing the cursors recovers the independent physical target execution (`run_erases`,
`denote_erases`). Skipped bodies reserve their syntactic preparation bands while preserving active
quantum/record observation (`run_reservations`). Local quantum certificates remain separate premises; this
module supplies the control-flow composition theorem (`Derivation.correct`, `compiled_execution_correct`),
not a complete-file certificate producer for compound guards.
-/

namespace FormalRV.Compile.GuardedExecutionSimulation

open FormalRV.QParamPPM
open GuardedObservation (State Simulates observe)
open GuardedTargetExecution (Action)
open ObservedPreparationExecution (Kraus)

def reservations : Action → Nat
  | .skip => 0
  | .atom (.preparation species _ _) => PreparationExecution.arity species
  | .atom _ => 0
  | .seq first second => reservations first + reservations second
  | .guard _ body => reservations body

/-- The false branch changes only the static reservation counter, never its active binding. -/
def run (leaf : TargetExecution.Action → State P → List (State P)) :
    Action → State P → List (State P)
  | .skip, state => [state]
  | .atom atom, state => leaf atom state
  | .seq first second, state => (run leaf first state).flatMap (run leaf second)
  | .guard pairs body, state =>
      if pairs.all state.physical.outcomes then run leaf body state
      else [state.reserve (reservations body)]

/-- Every outcome branch ends at the same statically reserved band boundary, including
nested skipped guards. Active bindings and visible records may still differ by branch. -/
theorem run_reservations
    (leaf : TargetExecution.Action → State P → List (State P))
    (hstep : ∀ atom state next, next ∈ leaf atom state →
      next.cursor.reserved = state.cursor.reserved + reservations (.atom atom))
    (program : Action) (state : State P) (next : State P)
    (hnext : next ∈ run leaf program state) :
    next.cursor.reserved = state.cursor.reserved + reservations program := by
  induction program generalizing state next with
  | skip =>
      have hn : next = state := List.mem_singleton.mp hnext
      simp only [hn, reservations, Nat.add_zero]
  | atom atom => exact hstep atom state next hnext
  | seq first second ihFirst ihSecond =>
      obtain ⟨middle, hm, hn⟩ := List.mem_flatMap.mp hnext
      rw [ihSecond middle next hn, ihFirst state middle hm, reservations, Nat.add_assoc]
  | guard pairs body ih =>
      simp only [run] at hnext
      split at hnext
      · exact ih state next hnext
      · have hn := List.mem_singleton.mp hnext
        subst next
        rfl

/-- Tracking source ports and records does not change which physical branches execute. -/
theorem run_erases (leaf : TargetExecution.Action → TargetExecution.Step P)
    (tracked : TargetExecution.Action → State P → List (State P))
    (hl : ∀ atom state, (tracked atom state).map State.physical = leaf atom state.physical)
    (program : Action) (state : State P) :
    (run tracked program state).map State.physical =
      GuardedTargetExecution.run leaf program state.physical := by
  induction program generalizing state with
  | skip => rfl
  | atom atom => exact hl atom state
  | seq first second ihFirst ihSecond =>
      simp only [run, GuardedTargetExecution.run, List.map_flatMap]
      simp_rw [ihSecond]
      rw [← List.flatMap_map, ihFirst]
  | guard pairs body ih =>
      simp only [run, GuardedTargetExecution.run]
      split
      · exact ih state
      · rfl

theorem denote_erases (leaf : TargetExecution.Action → TargetExecution.Step P)
    (tracked : TargetExecution.Action → State P → List (State P))
    (hl : ∀ atom state, (tracked atom state).map State.physical = leaf atom state.physical)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (budget fuel : Nat)
    (ctx : TargetExecution.Context) (program : FormalRV.QParamQEC.Syntax.Prog)
    (tree : Action)
    (expanded : GuardedTargetExecution.expand gadgets budget fuel ctx program.spine = .ok tree)
    (state : State P) :
    GuardedTargetExecution.denote leaf gadgets budget fuel ctx program state.physical =
      .ok ((run tracked tree state).map State.physical) := by
  simp only [GuardedTargetExecution.denote, expanded, Except.map, run_erases leaf tracked hl]

variable {P L : Type*} [Fintype P]

/-- The finite derivation checks both branches. Its guard selector comes from the source's
current record map; the false branch has its own postcondition after reserving the body. -/
inductive Derivation
    (atom : (State (Matrix P P ℂ) → Prop) → (State (Matrix P P ℂ) → Prop) →
      SourceExecution.Action → TargetExecution.Action → Prop) :
    (State (Matrix P P ℂ) → Prop) → (State (Matrix P P ℂ) → Prop) →
      SourceExecution.Action → Action → Prop where
  | skip (invariant) : Derivation atom invariant invariant .skip .skip
  | leaf {before after source target} (checked : atom before after source target) :
      Derivation atom before after source (.atom target)
  | seq {before middle after first second left right}
      (a : Derivation atom before middle first left)
      (b : Derivation atom middle after second right) :
      Derivation atom before after (.seq first second) (.seq left right)
  | targetSkip {before after source target}
      (checked : Derivation atom before after source target) :
      Derivation atom before after source (.seq target .skip)
  | guard {before after ctx site body target pair}
      (bodyChecked : Derivation atom before after body target)
      (selector : ∀ state, before state →
        state.cursor.records.lookup site.reg (ctx.index site.idx) = some pair)
      (skipped : ∀ state, before state → after (state.reserve (reservations target))) :
      Derivation atom before after (.guard ctx site body) (.guard [pair] target)

theorem Derivation.correct
    (atom : (State (Matrix P P ℂ) → Prop) → (State (Matrix P P ℂ) → Prop) →
      SourceExecution.Action → TargetExecution.Action → Prop)
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (observations : ExecutionMatch.Addressing → Kraus P L)
    (initial : CReg → Nat → Bool)
    (tracked : TargetExecution.Action → State (Matrix P P ℂ) → List (State (Matrix P P ℂ)))
    (hlocals : ∀ before after program instruction, atom before after program instruction →
      Simulates source (observe observations initial) before after program (tracked instruction))
    {before after : State (Matrix P P ℂ) → Prop}
    {program : SourceExecution.Action} {tree : Action}
    (checked : Derivation atom before after program tree) :
    Simulates source (observe observations initial) before after program (run tracked tree) := by
  induction checked with
  | skip invariant => exact GuardedObservation.simulates_skip source _ invariant
  | leaf checked => exact hlocals _ _ _ _ checked
  | seq a b iha ihb =>
      exact GuardedObservation.simulates_seq source _ _ _ _ _ _ _ _ iha ihb
  | targetSkip checked ih =>
      simpa only [run, List.flatMap_singleton'] using! ih
  | @guard before after ctx site body target pair checked selector skipped ih =>
      change Simulates source (observe observations initial) before after (.guard ctx site body)
        (fun state ↦ if [pair].all state.physical.outcomes then run tracked target state
          else [state.reserve (reservations target)])
      apply GuardedObservation.simulates_guard source _ before after ctx site body
        _ (run tracked target) (fun state ↦ state.reserve (reservations target)) ih
      · intro state hs
        simpa using! GuardedObservation.observe_selector observations initial state ctx site pair
          (selector state hs)
      · intro state _
        exact GuardedObservation.observe_reserve observations initial state _
      · exact skipped

/-- The source and target programs are the original ASTs, with independent expansion.
Each output retains its own active ports and record map until observation/physical erasure. -/
theorem compiled_execution_correct
    (atom : (State (Matrix P P ℂ) → Prop) → (State (Matrix P P ℂ) → Prop) →
      SourceExecution.Action → TargetExecution.Action → Prop)
    (source : Instrument.LeafAlgebra (Matrix L L ℂ))
    (target : TargetExecution.Action → TargetExecution.Step (Matrix P P ℂ))
    (observations : ExecutionMatch.Addressing → Kraus P L)
    (initial : CReg → Nat → Bool)
    (tracked : TargetExecution.Action → State (Matrix P P ℂ) → List (State (Matrix P P ℂ)))
    (hl : ∀ action state, (tracked action state).map State.physical = target action state.physical)
    (hlocals : ∀ before after program instruction, atom before after program instruction →
      Simulates source (observe observations initial) before after program (tracked instruction))
    (sourceGadgets : PPMGadgetEnv) (targetGadgets : List FormalRV.QParamQEC.Syntax.Gadget)
    (sourceContext : Instrument.Context) (targetContext : TargetExecution.Context)
    (sourceProgram : QParamPPMAST) (targetProgram : FormalRV.QParamQEC.Syntax.Prog)
    (sourceFuel targetFuel budget : Nat) (tree : Action)
    (expanded : GuardedTargetExecution.expand targetGadgets budget targetFuel targetContext
      targetProgram.spine = .ok tree)
    (before after : State (Matrix P P ℂ) → Prop)
    (checked : Derivation atom before after
      (SourceExecution.expand sourceGadgets sourceFuel sourceContext sourceProgram) tree)
    (state : State (Matrix P P ℂ)) (hs : before state) :
    ∃ outputs : List (State (Matrix P P ℂ)),
      GuardedTargetExecution.denote target targetGadgets budget targetFuel targetContext
        targetProgram state.physical = .ok (outputs.map State.physical) ∧
      Instrument.eval source sourceGadgets sourceFuel sourceContext sourceProgram
        (observe observations initial state) = .ok (outputs.map (observe observations initial)) ∧
      ∀ next ∈ outputs, after next := by
  have result := checked.correct atom source observations initial tracked hlocals state hs
  rw [SourceExecution.run_expand] at result
  exact ⟨run tracked tree state,
    denote_erases target tracked hl targetGadgets budget targetFuel targetContext targetProgram
      tree expanded state, result⟩

#verify_clean run_erases
#verify_clean run_reservations
#verify_clean denote_erases
#verify_clean Derivation.correct
#verify_clean compiled_execution_correct

end FormalRV.Compile.GuardedExecutionSimulation
