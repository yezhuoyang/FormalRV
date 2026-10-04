import FormalRV.Compile.Lowering.Scoped.ScopedPreparationReplay
import FormalRV.Compile.Source.SourceScope
import FormalRV.Examples.CompilerExport.AllFixtures

/-! The saved CCZ-port example is compiled as one sequence. All three relocated prepared
ports, the later measurement record and the source preparation matcher are constructed. -/
namespace FormalRV.CompilerExportTests.ScopedCursorSequence

open FormalRV.Compile FormalRV.QParamPPM
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open GuardedPreparationCursor (Cursor)

def cfg : LocalLowering.Config := { code := CCZPort.target.codes[0] }

def source : QParamPPMAST := CCZPort.source.progBody.getD .nop

def before : ScopedSequenceRecords.State := ⟨{}, ScopedRecordContext.empty⟩

def compiled := (ScopedSequenceRecords.lower cfg 1 before source).toOption.get (by rfl)

def context (env : Environment) : Instrument.Context :=
  { env := env.vars, aenv := env.arrays, place := fun i ↦ some i }

def input (env : Environment) (offset : ProgramRelocation.Offsets) : Cursor :=
  { reserved := env.eval offset.logical, addressing := { ancilla := env.ancilla } }

theorem initial (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedCursorContext.Invariant cfg offset 0 env (context env) before (input env offset) := by
  refine ⟨⟨?_, rfl, ?_, SymbolicPorts.Tracks.empty _ _ _⟩,
    RecordFamilies.Tracks.empty _ _, ?_, rfl, rfl⟩
  · funext name
    exact SourceScope.scalar_lookup _ _
  · intro wire
    exact congrArg some (Nat.zero_add wire).symm
  · change env.eval offset.logical + 0 = env.eval offset.logical
    omega

def finalCursor (env : Environment) (offset : ProgramRelocation.Offsets) :=
  compiled.2.execute offset 0 env (input env offset)

theorem generated_context (env : Environment) (offset : ProgramRelocation.Offsets) :
    ScopedCursorContext.Invariant cfg offset 0 env (context env) compiled.1.after
      (finalCursor env offset) :=
  compiled.2.context (initial env offset) (by decide) (by decide)

theorem all_three_ports (env : Environment) (offset : ProgramRelocation.Offsets)
    (i : Nat) (inside : i < 3) :
    (finalCursor env offset).addressing.ancilla (7 + i) =
      some ("LogicalAncilla", env.eval offset.logical + i, 0) := by
  change ((input env offset).prepare true .cczState 7).addressing.ancilla (7 + i) = _
  exact GuardedPreparationCursor.true_port (input env offset) .cczState 7 i inside

theorem unrelated_port (env : Environment) (offset : ProgramRelocation.Offsets)
    (i : Nat) (outside : ¬ (7 ≤ i ∧ i < 10)) :
    (finalCursor env offset).addressing.ancilla i = env.ancilla i := by
  change ((input env offset).prepare true .cczState 7).addressing.ancilla i = _
  exact GuardedPreparationCursor.other_port (input env offset) true .cczState 7 i outside

theorem record (env : Environment) (offset : ProgramRelocation.Offsets) :
    (finalCursor env offset).records.lookup .c 0 =
      some (env.eval offset.record + 4, env.eval offset.record + 6) := by
  change some (0 + (env.eval offset.record + 6) - 2, 0 + (env.eval offset.record + 6)) = _
  congr 2 <;> omega

def preparation : QParamPPMAST := match source with
  | .app first _ => first
  | _ => .nop

theorem actual_preparation : preparation = .prepMagic .cczState (.lit 7) := rfl

def prepared := (ScopedLeafEmission.lower cfg before.position.bindings before.position.position
  preparation).toOption.get (by rfl)

theorem preparation_match (env : Environment) (offset : ProgramRelocation.Offsets)
    (decls : List (String × String × Nat)) :
    DynamicPreparationMatch.Matched cfg.code decls (.leaf (context env) preparation)
      (ScopedLeafSyntax.action cfg (ScopedRecursiveContext.entry before.position.bindings
        before.position.position) offset 0 env prepared.op)
      (input env offset) (ScopedCursorContext.update prepared offset 0 env (input env offset)) :=
  ScopedPreparationReplay.matched prepared (initial env offset) (by decide)

theorem skipped_reserves_only (env : Environment) (offset : ProgramRelocation.Offsets) :
    ((input env offset).prepare false .cczState 7).reserved = env.eval offset.logical + 3 ∧
    ((input env offset).prepare false .cczState 7).addressing = (input env offset).addressing :=
  ⟨rfl, rfl⟩

theorem skipped_lookup_refused (offset : IdxExpr) :
    ScopedPortRelocation.resolve (.lit 7)
      ((ScopedPortRelocation.prepare 1 false (.lit 7) (.lit 0) 3).map
        (ScopedPortRelocation.move offset 0)) = .error () := rfl

#verify_clean initial
#verify_clean generated_context
#verify_clean all_three_ports
#verify_clean unrelated_port
#verify_clean record
#verify_clean actual_preparation
#verify_clean preparation_match
#verify_clean skipped_reserves_only
#verify_clean skipped_lookup_refused

end FormalRV.CompilerExportTests.ScopedCursorSequence
