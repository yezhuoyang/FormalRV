import FormalRV.Compile.Lowering.Walk.RecordFamilyBinderContext
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopScope
import FormalRV.Compile.Lowering.Scoped.Loop.ScopedLoopSyntax
import FormalRV.Examples.CompilerExport.ScopedFamilyConsumers

/-! Actual multiple-writer exports survive the consumer loop's binding. Reusing the producer's
binder is also safe inside its family body; changing a free bound parameter is refused. -/
namespace FormalRV.CompilerExportTests.FamilyBinderReentry

open FormalRV.Compile
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open OrderedFamilySelectors (actualFamily)
open ScopedFamilyConsumers (cfg before source compiled)

def offset : ProgramRelocation.Offsets := ⟨.lit 0, .lit 0, .lit 0, .lit 0⟩

def bodyReceipt : ScopedRecursiveLowering.Lowered cfg 1 0 before source
    (ScopedRecursiveLowering.basic 0 compiled.1) := .basic (.sequence compiled.2)

def current (env : Environment) (iteration : Nat) :=
  ScopedLoopIterations.environment env "j" 0 iteration

def actualLoop : FormalRV.QParamQEC.Syntax.Prog :=
  match MultipleWriterRecordsFixture.target.body with
  | .seq _ loop => loop
  | _ => .skip

def sourceLoop : FormalRV.QParamPPM.QParamPPMAST :=
  match MultipleWriterRecordsFixture.source.progBody with
  | some (.app _ loop) => loop
  | _ => .nop

def actualBody : FormalRV.QParamQEC.Syntax.Prog :=
  match actualLoop with
  | .forRange _ _ _ body => body
  | _ => .skip

noncomputable def actual_body_decoding (env : Environment)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (RelocatedSurgerySyntax.context env)
      actualBody.spine (bodyReceipt.tree offset 0 env) := by
  apply TargetComposition.Derivation.primitive (.conditional _ _) ?_ .nil
  simp only [GuardedTargetExecution.atomic, TargetExecution.expand,
    TranslationValidation.readPrefix, TargetExecution.Context.selector,
    RelocatedSurgerySyntax.context, ZeroFrame.band, TargetExecution.Context.target,
    ZeroFrame.target, ScopedFamilyConditional.Result.action, ScopedRecordOrigins.movePair,
    Except.bind, Bind.bind, Except.pure, Pure.pure]
  congr 1
  congr 1
  apply congrArg₂ TargetExecution.Action.conditional
  · exact (OrderedFamilySelectors.actual_emitted env).symm
  · simp [LogicalRelocation.target, LogicalRelocation.factor,
      TranslationValidation.groundTarget, TranslationValidation.groundFactor,
      show cfg.dataFamily = "LogicData" from rfl, show cfg.base = .lit 0 from rfl,
      show cfg.code.k = 1 from rfl, Environment.eval, nexpr_eval]

noncomputable def actual_loop_decoding (env : Environment)
    (gadgets : List FormalRV.QParamQEC.Syntax.Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 3 fuel (RelocatedSurgerySyntax.context env)
      [actualLoop] (ScopedLoopSyntax.tree bodyReceipt env offset 0 "j" (.lit 0) (.var "n")) := by
  apply TargetComposition.Derivation.range
    (fun i ↦ bodyReceipt.tree offset 0 (current env i))
  · intro i inside
    exact actual_body_decoding (current env i) gadgets fuel
  · exact .nil

theorem bases_stable (env : Environment) (iteration : Nat) :
    ScopedResourceWindows.bases (current env iteration) offset
      (ScopedResourceWindows.position before) =
        ScopedResourceWindows.bases env offset (ScopedResourceWindows.position before) := by
  simp [ScopedResourceWindows.bases, ScopedResourceWindows.position, before,
    ScopedFamilyConsumers.entry, current, ScopedLoopIterations.environment,
    EnvironmentTransport.bind, Environment.eval, nexpr_eval, offset,
    ScopedRecursiveContext.entry, List.lookup]

theorem names_current (env : Environment) (fresh : ChoiceSpine.Fresh env) (iteration : Nat) :
    ChoiceSpine.Fresh (current env iteration) := by
  intro serial
  have yes : ChoiceSpine.yesName serial ≠ "j" := by
    intro equal
    have size := congrArg String.length equal
    simp [ChoiceSpine.yesName] at size
    change 4 + serial.repr.length = 1 at size
    omega
  have no : ChoiceSpine.noName serial ≠ "j" := by
    intro equal
    have size := congrArg String.length equal
    simp [ChoiceSpine.noName] at size
    change 4 + serial.repr.length = 1 at size
    omega
  simpa [current, ScopedLoopIterations.environment, EnvironmentTransport.bind, List.lookup,
    beq_eq_false_iff_ne.mpr yes, beq_eq_false_iff_ne.mpr no] using fresh serial

theorem consumer_free : RecordFamilyBinderContext.familyFree "j" actualFamily = true := by
  decide +kernel

theorem shadowed_producer_free :
    RecordFamilyBinderContext.familyFree "i" actualFamily = true := by decide +kernel

theorem changing_bound_refused :
    RecordFamilyBinderContext.familyFree "n" actualFamily = false := by decide +kernel

theorem consumer_records (env : Environment) (iteration : Nat)
    (records : ExecutionSimulation.Records)
    (valid : RecordFamilies.Tracks env [.loop actualFamily] records) :
    RecordFamilies.Tracks (EnvironmentTransport.bind env "j" iteration)
      [.loop actualFamily] records :=
  (RecordFamilyBinderContext.tracks env "j" iteration [.loop actualFamily] records
    (by decide +kernel)).mpr valid

theorem shadowed_records (env : Environment) (iteration : Nat)
    (records : ExecutionSimulation.Records)
    (valid : RecordFamilies.Tracks env [.loop actualFamily] records) :
    RecordFamilies.Tracks (EnvironmentTransport.bind env "i" iteration)
      [.loop actualFamily] records :=
  (RecordFamilyBinderContext.tracks env "i" iteration [.loop actualFamily] records
    (by decide +kernel)).mpr valid

theorem shadowed_constraints_removed :
    ScopedLoopScope.bodyScope
      [⟨"i", .lit 0, .var "n"⟩, ⟨"k", .lit 0, .var "i"⟩, ⟨"j", .lit 0, .var "n"⟩]
      "i" (.lit 0) (.var "n") = [⟨"i", .lit 0, .var "n"⟩, ⟨"j", .lit 0, .var "n"⟩] := rfl

theorem self_dependent_bounds_refused :
    (ScopedLoopScope.enter [] "i" (.var "i") (.var "n")).isSome = false := by decide +kernel

theorem consumer_loop (env : Environment) (inputs : List GuardedPreparationCursor.Cursor)
    (nonempty : inputs ≠ [])
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset 0 (current env 0)
      (CheckedExecution.sourceContext (current env 0)) before c)
    (floors : ∀ c ∈ inputs, ScopedResourceContext.Invariant cfg (current env 0) offset before c)
    (names : ChoiceSpine.Fresh env)
    (gadgets : FormalRV.QParamPPM.PPMGadgetEnv) (fuel : Nat) :
    (SparseReplay.certifyAll cfg.code MultipleWriterRecordsFixture.target.mergedDecls inputs
      (SourceExecution.expand gadgets fuel (CheckedExecution.sourceContext env)
        sourceLoop)
      (ScopedLoopSyntax.tree bodyReceipt env offset 0 "j" (.lit 0) (.var "n"))).isSome = true := by
  have allocated (i : Nat) : ScopedAllocationContext.Allocated (current env i) 0 1
      before.position.bindings := by
    have empty := ScopedAllocationContext.allocated_empty (current env i) 0 1
    exact ⟨empty.covered, empty.separated, empty.room⟩
  have imports (i : Nat) : OriginAllocationLedger.Imports (current env i) 0 offset.logical
      before.position.bindings.ledger := by
    simp [OriginAllocationLedger.Imports, before, ScopedFamilyConsumers.entry]
  have conditions (i : Nat) (inside : i < env.eval (.var "n")) :
      bodyReceipt.Conditions (current env i) offset 0
        MultipleWriterRecordsFixture.target.mergedDecls := by
    simpa only [current, ScopedLoopIterations.environment, Nat.zero_add] using
      ScopedFamilyConsumers.iteration_scope env i inside
  have ordered (i : Nat) : ReservationTraversal.Ordered
      (ScopedResourceWindows.bases (current env i) offset (ScopedResourceWindows.position before))
      (ScopedResourceWindows.bases (current env (i + 1)) offset
        (ScopedResourceWindows.position before)) := by
    rw [bases_stable, bases_stable]
    exact ReservationTraversal.Ordered.refl _
  obtain ⟨cursors, initial, invariants, steps⟩ := ScopedLoopIterations.histories bodyReceipt env
    "j" 0 (env.eval (.var "n")) offset 0 rfl rfl (by decide +kernel) (by decide +kernel)
    (fun i _ ↦ allocated i) (fun i _ ↦ imports i) (by decide) (by decide) (by decide)
    (by decide) conditions (fun i _ ↦ names_current env names i)
    (fun i _ ↦ ordered i) inputs nonempty valid floors
    (gadgets := gadgets) (fuel := fuel)
  have replay := ScopedLoopSyntax.source_range bodyReceipt env offset 0 "j" (.lit 0) (.var "n")
    (.lit 0) (.var "n") rfl rfl gadgets fuel MultipleWriterRecordsFixture.target.mergedDecls
    cursors (by simpa only [show env.eval (.lit 0) = 0 from rfl, Nat.sub_zero] using steps)
  rw [initial] at replay
  exact replay.accepted nonempty

#verify_clean bases_stable
#verify_clean names_current
#verify_clean actual_body_decoding
#verify_clean actual_loop_decoding
#verify_clean consumer_free
#verify_clean shadowed_producer_free
#verify_clean changing_bound_refused
#verify_clean consumer_records
#verify_clean shadowed_records
#verify_clean shadowed_constraints_removed
#verify_clean self_dependent_bounds_refused
#verify_clean consumer_loop

end FormalRV.CompilerExportTests.FamilyBinderReentry
