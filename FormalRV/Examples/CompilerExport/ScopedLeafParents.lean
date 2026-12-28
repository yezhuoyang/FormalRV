import FormalRV.Compile.Lowering.Scoped.Sequence.ScopedSequenceLowering
import FormalRV.Examples.CompilerExport.RelocatedProgram

/-! Compile the saved loop's actual Y preparation and measurement through the scoped leaf
path. The result constructs its ports and widths; no temporary operand list is supplied. -/
namespace FormalRV.CompilerExportTests.ScopedLeafParents

open FormalRV.Compile FormalRV.QParamPPM FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)

def cfg : LocalLowering.Config := { code := ScopedLoopParents.code }

def source : QParamPPMAST := match ScopedLoopParentsFixture.source.progBody with
  | some (.app _ (.forRange _ _ _ (.app _ body))) => body
  | _ => .nop

def prepared := (ScopedLeafEmission.lower cfg OriginAllocationContext.incoming.enter {}
  OriginAllocationContext.second).toOption.get (show
    (ScopedLeafEmission.lower cfg OriginAllocationContext.incoming.enter {}
      OriginAllocationContext.second).toOption.isSome = true from rfl)

def measured :=
  let attempt := ScopedLeafEmission.lower cfg (prepared.bindings 1) prepared.after source
  attempt.toOption.get (show attempt.toOption.isSome = true from rfl)

theorem source_measurement : source = .measP ScopedLoweringParents.factors ⟨.lit 0, .c⟩ := rfl

theorem prepared_ports : (prepared.bindings 1).ports = OriginAllocationContext.inside.ports := rfl

theorem prepared_allocated (env : Environment) :
    ScopedAllocationContext.Allocated env 0 1 (prepared.bindings 1) := by
  apply prepared.allocated
  apply (OriginAllocationContext.incoming_allocated env).enter 1 (by omega)
  change ∀ r ∈ [OriginAllocationLedger.reserve 0 (.lit 0) 1], r.depth ≤ 0
  simp [OriginAllocationLedger.reserve]

theorem measured_allocated (env : Environment) :
    ScopedAllocationContext.Allocated env 0 1 (measured.bindings 1) :=
  measured.allocated (prepared_allocated env)

theorem origins : measured.surgery.factors = RelocatedParents.temporary := rfl

theorem resource_totals (env : Environment) :
    env.eval measured.after.physical = 43 ∧ env.eval measured.after.syndrome = 36 ∧
      env.eval measured.after.record = 6 := by
  change env.eval (.add (.add (.lit 0) (.lit 7))
      (LogicalRelocation.width ScopedLoopParents.code RelocatedParents.temporary)) = 43 ∧
    env.eval (.add (.lit 0)
      (LogicalRelocation.width ScopedLoopParents.code RelocatedParents.temporary)) = 36 ∧
    6 = 6
  simp only [Environment.eval, nexpr_eval] at ⊢
  have width := RelocatedParents.width_all_indices env
  change (LogicalRelocation.width ScopedLoopParents.code RelocatedParents.temporary).eval
    (fun name ↦ (env.vars.lookup name).getD 0) env.arrays = 36 at width
  rw [width]
  decide

theorem erased_leaf_undercounts (env : Environment) :
    env.eval (LocalLowering.next cfg
      (ScopedRecursiveContext.entry (prepared.bindings 1) prepared.after)
      (ScopedLeafLowering.eraseOp measured.op)).syndrome = 18 := by
  change env.eval (.add (.lit 0) (SurgeryComposition.width ScopedLoopParents.code
    [ScopedParentCount.logical 0 (.lit 0), ScopedParentCount.logical 0 (.lit 0)])) = 18
  simp [SurgeryComposition.width, ParentCount.count, ParentCount.first, ParentCount.equalIndex,
    ScopedParentCount.logical, ScopedLoopParents.code, ScopedLoopParentsFixture.target,
    Environment.eval, nexpr_eval]

theorem actual_protocol :
    ScopedLeafEmission.protocol cfg (ScopedRecursiveContext.entry (prepared.bindings 1)
      prepared.after) measured.surgery.factors = RelocatedProgram.temporary := rfl

theorem checked (i : Nat) :
    (ProgramRelocation.protocol RelocatedProgram.offsets 0
      (ScopedLeafEmission.protocol cfg (ScopedRecursiveContext.entry (prepared.bindings 1)
        prepared.after) measured.surgery.factors)).check ScopedLoopParents.code
          ScopedLoopParentsFixture.target.mergedDecls (ScopedLoweringParents.environment i) =
            true := by
  rw [actual_protocol]
  exact RelocatedProgram.checked i

def decoding (env : Environment) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (CheckedExecution.targetContext env)
      (measured.instructions.map (ProgramRelocation.program RelocatedProgram.offsets 0))
      (.seq (.atom (.measurement env (RelocatedSurgerySyntax.decoded RelocatedProgram.placed)))
        .skip) := measured.decoding RelocatedProgram.offsets 0 env gadgets fuel

def body : QParamPPMAST := match ScopedLoopParentsFixture.source.progBody with
  | some (.app _ (.forRange _ _ _ body)) => body
  | _ => .nop

def initial : ScopedSequenceLowering.State := ⟨OriginAllocationContext.incoming.enter, {}⟩

def whole := (ScopedSequenceLowering.lower cfg 1 initial body).toOption.get
  (show (ScopedSequenceLowering.lower cfg 1 initial body).toOption.isSome = true from rfl)

theorem actual_body : body = .app OriginAllocationContext.second source := rfl

theorem whole_result : whole.1.after.bindings = measured.bindings 1 ∧
    whole.1.after.position = measured.after ∧
    whole.1.instructions = prepared.instructions ++ measured.instructions := ⟨rfl, rfl, rfl⟩

theorem whole_allocated (env : Environment) :
    ScopedAllocationContext.Allocated env 0 1 whole.1.after.bindings := by
  apply whole.2.allocated
  apply (OriginAllocationContext.incoming_allocated env).enter 1 (by omega)
  change ∀ r ∈ [OriginAllocationLedger.reserve 0 (.lit 0) 1], r.depth ≤ 0
  simp [OriginAllocationLedger.reserve]

def whole_decoding (env : Environment) (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 3 fuel (CheckedExecution.targetContext env)
      (whole.1.instructions.map (ProgramRelocation.program RelocatedProgram.offsets 0))
      (.seq (.atom (.preparation .yState "LogicalAncilla"
        (env.eval ScopedLoweringParents.offset, env.eval ScopedLoweringParents.offset + 1)))
        (.seq (.atom (.measurement env (RelocatedSurgerySyntax.decoded RelocatedProgram.placed)))
          .skip)) := by
  rw [whole_result.2.2, List.map_append]
  apply TargetComposition.Derivation.preparation
  · simp [LocalLowering.preparationBand, LocalLowering.delivery, ScopedRecursiveContext.entry,
      ScopedAllocationContext.State.enter, ProgramRelocation.statement, ProgramRelocation.band,
      RelocatedProgram.offsets, GuardedTargetExecution.atomic, TargetExecution.expand,
      TranslationValidation.readPrefix, CheckedExecution.targetContext,
      ValidationTraversal.offsetBand,
      Band.at, PreparationExecution.arity, Environment.eval, nexpr_eval, Except.bind, Bind.bind,
      Except.pure, Pure.pure]
    rfl
  · exact decoding env gadgets fuel

#verify_clean source_measurement
#verify_clean prepared_ports
#verify_clean prepared_allocated
#verify_clean measured_allocated
#verify_clean origins
#verify_clean resource_totals
#verify_clean erased_leaf_undercounts
#verify_clean actual_protocol
#verify_clean checked
#verify_clean decoding
#verify_clean actual_body
#verify_clean whole_result
#verify_clean whole_allocated
#verify_clean whole_decoding

end FormalRV.CompilerExportTests.ScopedLeafParents
