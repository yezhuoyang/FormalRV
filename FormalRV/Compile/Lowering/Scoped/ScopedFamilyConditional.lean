import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordWrites
import FormalRV.Compile.Lowering.Records.SymbolicFamilySelector

/-!
# Conditional frames with generated family selectors

This module lowers conditional frames with lexical reader scopes and generated family selectors: `lower`
produces a `Result`, and the same accepted receipt determines the emitted syntax, its relocated action and
source matching (`Result.instruction`, `Result.action`, `Result.atomic`, `Result.decoding`, `Result.matched`).
Relocation is semantic and origin-sensitive; the compiler does not re-solve a moved family.
-/

namespace FormalRV.Compile.ScopedFamilyConditional

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band LTarget Stmt Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment groundTarget)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)
open SymbolicSelectorRange (Bound Holds)

structure Result (cfg : Config) (scope : List Bound) (ports : List ScopedPortRelocation.Export)
    (records : List ScopedRecordOrigins.Export) (site : CSite) (source : List PFactorS) where
  index : IdxExpr
  pair : Band × Nat
  target : LTarget
  indexed : SourceIndex.lower site.idx = some index
  selected : SymbolicFamilySelector.Read scope site.reg index records (some pair)
  lowered : ScopedLeafLowering.factors cfg ports source = .ok target

def lower (cfg : Config) (scope : List Bound) (ports : List ScopedPortRelocation.Export)
    (records : List ScopedRecordOrigins.Export) (site : CSite) (source : List PFactorS) :
    Except Unit (Result cfg scope ports records site source) := do
  match indexed : SourceIndex.lower site.idx with
  | none => .error ()
  | some index =>
      let ⟨some pair, selected⟩ ← SymbolicFamilySelector.resolve scope site.reg index records
        | .error ()
      match lowered : ScopedLeafLowering.factors cfg ports source with
      | .error message => .error message
      | .ok target => .ok ⟨index, pair, target, indexed, selected, lowered⟩

def Result.instruction (result : Result cfg scope ports records site source) : Stmt :=
  .condFrame [.bits .cRec result.pair.1 result.pair.2] result.target

def Result.action (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    TargetExecution.Action :=
  .conditional ((ScopedRecordOrigins.movePair offset.record above result.pair).1.at env)
    (groundTarget env (LogicalRelocation.target offset.logical above result.target))

theorem Result.atomic (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    GuardedTargetExecution.atomic (CheckedExecution.targetContext env)
      [.stmt (ProgramRelocation.statement offset above result.instruction)] =
        .ok (.atom (result.action offset above env)) := by
  simp only [GuardedTargetExecution.atomic, TargetExecution.expand, Result.instruction,
    ProgramRelocation.statement, List.map_cons, List.map_nil, ProgramRelocation.selector,
    ProgramRelocation.Offsets.classical, TranslationValidation.readPrefix,
    TargetExecution.Context.selector, CheckedExecution.targetContext, ZeroFrame.band,
    TargetExecution.Context.target, ZeroFrame.target, Result.action, ScopedRecordOrigins.movePair]
  rfl

def Result.decoding (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel budget : Nat) (rest : List Prog)
    (tail : GuardedTargetExecution.Action)
    (continuation : TargetComposition.Derivation gadgets budget fuel
      (CheckedExecution.targetContext env) rest tail) :
    TargetComposition.Derivation gadgets (budget + 1) fuel (CheckedExecution.targetContext env)
      (.stmt (ProgramRelocation.statement offset above result.instruction) :: rest)
      (.seq (.atom (result.action offset above env)) tail) :=
  .primitive (.conditional _ _) (result.atomic offset above env) continuation

theorem Result.matched (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor) (positive : 0 < cfg.code.k)
    (within : Holds env scope)
    (valid : FactorCompilation.Scope env ctx cursor cfg.base
      (ScopedPortRelocation.erase (ports.map (ScopedPortRelocation.move offset.logical above))))
    (family : cursor.family = "LogicalAncilla")
    (data : cursor.addressing.dataFamily = cfg.dataFamily)
    (tracked : RecordFamilies.Tracks env
      (ScopedRecordOrigins.erase (records.map (ScopedRecordOrigins.move offset.record above)))
      cursor.records) :
    DynamicPreparationMatch.Matched cfg.code decls (.guard ctx site (.leaf ctx (.frameP source)))
      (result.action offset above env) cursor cursor := by
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.conditional
  · rw [valid.index env ctx cursor cfg.base _ site.idx result.index result.indexed]
    exact result.selected.placed_lookup env within offset.record above cursor.records tracked
  · apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base
      (ports.map (ScopedPortRelocation.move offset.logical above)) valid family source
    rw [data, ScopedPortRelocation.list_move]
    change Except.map _ (ScopedLeafLowering.factors cfg ports source) = _
    rw [result.lowered]
    rfl

#verify_clean lower
#verify_clean Result.atomic
#verify_clean Result.decoding
#verify_clean Result.matched

end FormalRV.Compile.ScopedFamilyConditional
