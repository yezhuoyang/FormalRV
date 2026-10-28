import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopLowering
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopRecursiveRecords
import FormalRV.Compile.Lowering.Scoped.ScopedConditionAdmission
import FormalRV.Examples.CompilerExport.ScopedLoopExit

/-! The actual guarded-preparation example enters the executable retained-loop lowering.
Its positions, resource pitches, effect mask and emitted loop are generated from the caller
and parsed body. Execution checks cover zero, one and three trips; emitted decoding is uniform.
The general lowering theorem still exposes body semantic conditions as explicit premises. -/
namespace FormalRV.CompilerExportTests.GeneratedScopedLoop

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)
open ScopedEffectReentry (cfg empty body)
open ScopedEffectIterations (offset current current_index names_current)

set_option Elab.async false

def candidate := ScopedLoopLowering.lower cfg [] offset 0 1 0 empty [] "i" (.lit 0) (.var "n") body

theorem accepted : candidate.isSome = true := by decide +kernel

def compiled := candidate.get accepted

theorem source_shape : GuardComposition.Loop.source.progBody.getD .nop =
    .forRange "i" (.lit 0) (.var "n") body := rfl

def entryCheck (state : ScopedSequenceRecords.State) : Bool :=
  state.position.bindings.ports.isEmpty && state.position.bindings.records.isEmpty &&
    state.position.bindings.ledger.isEmpty && state.records.exports.isEmpty &&
    state.position.bindings.next == .mul (.var "i") (.lit 2) &&
    state.position.position.bindings.ports.isEmpty &&
    state.position.position.bindings.records.isEmpty &&
    state.position.position.bindings.next == .lit 0 &&
    state.position.position.physical == .mul (.var "i") (.lit 3) &&
    state.position.position.record == .mul (.var "i") (.lit 2) &&
    state.position.position.syndrome == .lit 0 && state.position.position.serial == 0

theorem entryCheck_sound (state : ScopedSequenceRecords.State)
    (checked : entryCheck state = true) : state = ScopedEffectIterations.start := by
  rcases state with ⟨⟨⟨ports, families, next, ledger⟩,
    ⟨⟨flatPorts, flatRecords, flatNext⟩, physical, syndrome, record, serial⟩⟩, ⟨exports, erasure⟩⟩
  simp only [entryCheck, Bool.and_eq_true_iff, List.isEmpty_iff, beq_iff_eq] at checked
  rcases checked with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

theorem entry_checked : entryCheck compiled.entry = true := by decide +kernel

theorem entry_shape : compiled.entry = ScopedEffectIterations.start :=
  entryCheck_sound _ entry_checked

def obligations := ScopedConditionPlan.recursive compiled.lowered offset 0

theorem conditions_admitted :
    compiled.admit [⟨"i", .lit 0, .var "n"⟩]
      GuardComposition.Loop.target.mergedDecls = true := by decide +kernel

theorem hygiene_admitted : ScopedLoopEnvironment.check "i" (.var "n") [] = true := by
  decide +kernel

theorem generated_yes_name_refused :
    ScopedLoopEnvironment.check "rv_g42" (.var "n") [] = false := by decide +kernel

theorem generated_no_name_refused :
    ScopedLoopEnvironment.check "rv_e7" (.var "n") [] = false := by decide +kernel

theorem shadowed_scope_refused :
    ScopedLoopEnvironment.check "i" (.var "n") [⟨"i", .lit 0, .var "n"⟩] = false := by
  decide +kernel

theorem dependent_upper_refused : ScopedLoopEnvironment.check "i" (.var "i") [] = false := by
  decide +kernel

theorem missing_declaration_refused :
    ScopedConditionAdmission.admit [⟨"i", .lit 0, .var "n"⟩] [] obligations = false := by
  decide +kernel

theorem missing_scope_refused :
    ScopedConditionAdmission.admit [] GuardComposition.Loop.target.mergedDecls obligations =
      false := by decide +kernel

theorem scope_current (env : Environment) (i : Nat) (inside : i < env.eval (.var "n")) :
    SymbolicSelectorRange.Holds (current env i) [⟨"i", .lit 0, .var "n"⟩] := by
  intro b member
  obtain rfl := List.mem_singleton.mp member
  change (current env i).eval (.lit 0) ≤ (current env i).eval (.var "i") ∧
    (current env i).eval (.var "i") < (current env i).eval (.var "n")
  rw [current_index]
  exact ⟨Nat.zero_le _, by simpa [current, ScopedLoopIterations.environment,
    EnvironmentTransport.bind, Environment.eval, nexpr_eval] using inside⟩

theorem replay (env : Environment) (inputs : List Cursor) (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 env
      (CheckedExecution.sourceContext env) empty c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg env offset empty c)
    (names : ChoiceSpine.Fresh env) (fuel : Nat) :
    ∃ after, SparseReplay.Derivation cfg.code GuardComposition.Loop.target.mergedDecls inputs
      (SourceExecution.expand [] fuel (CheckedExecution.sourceContext env)
        (GuardComposition.Loop.source.progBody.getD .nop))
      (DynamicPreparationMatch.spine (compiled.tree env)) after ∧
      ScopedAllocationContext.Allocated env 0 0 (compiled.after 0).position.bindings ∧
      ∀ c ∈ after, ScopedSparseReplay.Invariant cfg offset 0 env
        (CheckedExecution.sourceContext env) (compiled.after 0) c ∧
        ScopedResourceContext.Invariant cfg env offset (compiled.after 0) c := by
  have ready : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  rw [source_shape]
  exact ScopedLoopLowering.correct_scoped compiled (Option.some_get accepted).symm
    (decls := GuardComposition.Loop.target.mergedDecls)
    env (.lit 0) (.var "n") rfl rfl ready (by decide) (by decide)
    (by decide) conditions_admitted hygiene_admitted (by simp [SymbolicSelectorRange.Holds])
    names inputs nonempty
    0 (by decide) valid floors (ScopedAllocationContext.allocated_empty env 0 0)

theorem certified_from_empty (n fuel : Nat) :
    (SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n))
        (GuardComposition.Loop.source.progBody.getD .nop))
      (compiled.tree (ScopedLoopExit.environment n))).isSome = true := by
  obtain ⟨_, derivation, _⟩ := replay (ScopedLoopExit.environment n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (ScopedLoopExit.initial_names n) fuel
  exact derivation.accepted (by simp)

theorem certified_records_from_empty (n fuel : Nat) :
    ∃ certificate, SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls [{}]
      (SourceExecution.expand [] fuel
        (CheckedExecution.sourceContext (ScopedLoopExit.environment n))
        (GuardComposition.Loop.source.progBody.getD .nop))
      (compiled.tree (ScopedLoopExit.environment n)) = some certificate ∧
      ∀ final ∈ certificate.after, RecursiveRecordHistory.Execution (ScopedLoopExit.environment n)
        (ScopedLoopRecursiveRecords.summary compiled) {} final.records := by
  let env := ScopedLoopExit.environment n
  have ready : PlacedAllocation.Ready env offset.logical 0 empty.position.bindings := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [empty, OriginAllocationLedger.Covers, PlacedAllocation.Separated]
  obtain ⟨after, replay, histories⟩ := ScopedLoopRecursiveRecords.execution compiled
    (Option.some_get accepted).symm env (.lit 0) (.var "n") rfl rfl ready
    (by decide) (by decide) (by decide) conditions_admitted hygiene_admitted
    (by simp [SymbolicSelectorRange.Holds]) (ScopedLoopExit.initial_names n) [{}] (by simp)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial n)
    (fun c member ↦ List.mem_singleton.mp member ▸ ScopedLoopExit.initial_floors n)
    (fuel := fuel)
  rw [← source_shape] at replay
  obtain ⟨certificate, accepted, ending⟩ :=
    Option.map_eq_some_iff.mp (ScopedSparseReplay.producer_after replay (by simp))
  refine ⟨certificate, accepted, ?_⟩
  intro final member
  obtain ⟨initial, present, executed⟩ := histories final (ending ▸ member)
  obtain rfl := List.mem_singleton.mp present
  exact executed

def check (n : Nat) : Bool :=
  (SparseReplay.certifyAll cfg.code GuardComposition.Loop.target.mergedDecls [{}]
    (SourceExecution.expand [] 8 (CheckedExecution.sourceContext (ScopedLoopExit.environment n))
      (GuardComposition.Loop.source.progBody.getD .nop))
    (compiled.tree (ScopedLoopExit.environment n))).isSome

theorem zero_trips : check 0 = true := by decide +kernel

theorem one_trip : check 1 = true := by decide +kernel

theorem three_trips : check 3 = true := by decide +kernel

theorem emitted (env : Environment) (gadgets) (budget fuel : Nat)
    (enough : compiled.lowered.budget + 2 ≤ budget) :
    GuardedTargetExecution.expand gadgets budget fuel (RelocatedSurgerySyntax.context env)
      [compiled.program] = .ok (compiled.tree env) :=
  TargetFuel.expand_le gadgets _ _ enough (Nat.zero_le fuel)
    (compiled.decoding env gadgets 0).expands

#verify_clean accepted
#verify_clean source_shape
#verify_clean entryCheck_sound
#verify_clean entry_checked
#verify_clean entry_shape
#verify_clean conditions_admitted
#verify_clean hygiene_admitted
#verify_clean generated_yes_name_refused
#verify_clean generated_no_name_refused
#verify_clean shadowed_scope_refused
#verify_clean dependent_upper_refused
#verify_clean missing_declaration_refused
#verify_clean missing_scope_refused
#verify_clean scope_current
#verify_clean replay
#verify_clean certified_from_empty
#verify_clean certified_records_from_empty
#verify_clean zero_trips
#verify_clean one_trip
#verify_clean three_trips
#verify_clean emitted

end FormalRV.CompilerExportTests.GeneratedScopedLoop
