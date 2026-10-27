import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordSelector
import FormalRV.Compile.Lowering.Scoped.ScopedFamilyConditional
import FormalRV.Compile.Lowering.Scoped.Sparse.ScopedSparseReplay

/-!
# Conditional frames over recursive record contexts

Conditional frames consume the accumulated recursive record context. Record bands are already placed in that
context, and operand origins are relocated exactly once. `lower` produces a `Result` whose accepted selector
is used directly by source matching and by decoding the emitted instruction (`Result.instruction`,
`Result.decoding`, `Result.matched`, `Result.sparse_matched`, `Result.replay`).
-/

namespace FormalRV.Compile.RecursiveRecordConditional

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band LTarget Stmt Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment groundTarget)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)
open SymbolicSelectorRange (Bound Holds)
open RecursiveRecordSummary (Summary Tracks)

structure Result (cfg : Config) (scope : List Bound) (ports : List ScopedPortRelocation.Export)
    (records : Summary) (site : CSite) (source : List PFactorS) where
  index : IdxExpr
  band : Band
  target : LTarget
  indexed : SourceIndex.lower site.idx = some index
  selected : RecursiveRecordSelector.Read scope site.reg index [] records (some band)
  lowered : ScopedLeafLowering.factors cfg ports source = .ok target

def lower (cfg : Config) (scope : List Bound) (ports : List ScopedPortRelocation.Export)
    (records : Summary) (site : CSite) (source : List PFactorS) :
    Except Unit (Result cfg scope ports records site source) := do
  match indexed : SourceIndex.lower site.idx with
  | none => .error ()
  | some index =>
      let ⟨some band, selected⟩ ← RecursiveRecordSelector.resolve scope site.reg index [] records
        | .error ()
      match lowered : ScopedLeafLowering.factors cfg ports source with
      | .error message => .error message
      | .ok target => .ok ⟨index, RecordBandNormalization.band band, target, indexed,
          .normalized selected, lowered⟩

def Result.instruction (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) : Stmt :=
  .condFrame [.bits .cRec result.band 0]
    (LogicalRelocation.target offset.logical above result.target)

def Result.action (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    TargetExecution.Action :=
  .conditional (result.band.at env)
    (groundTarget env (LogicalRelocation.target offset.logical above result.target))

theorem Result.atomic (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment) :
    GuardedTargetExecution.atomic (RelocatedSurgerySyntax.context env)
      [.stmt (result.instruction offset above)] =
        .ok (.atom (result.action offset above env)) := by
  simp only [GuardedTargetExecution.atomic, TargetExecution.expand, Result.instruction,
    TranslationValidation.readPrefix, TargetExecution.Context.selector,
    RelocatedSurgerySyntax.context, ZeroFrame.band, TargetExecution.Context.target,
    ZeroFrame.target, Result.action]
  rfl

def Result.decoding (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (gadgets : List Gadget) (fuel : Nat) :
    TargetComposition.Derivation gadgets 2 fuel (RelocatedSurgerySyntax.context env)
      [.stmt (result.instruction offset above)]
      (.seq (.atom (result.action offset above env)) .skip) :=
  .primitive (.conditional _ _) (result.atomic offset above env) .nil

theorem Result.matched (result : Result cfg scope ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) (env : Environment)
    (ctx : Instrument.Context) (cursor : Cursor) (positive : 0 < cfg.code.k)
    (within : Holds env scope)
    (valid : FactorCompilation.Scope env ctx cursor cfg.base
      (ScopedPortRelocation.erase (ports.map (ScopedPortRelocation.move offset.logical above))))
    (family : cursor.family = "LogicalAncilla")
    (data : cursor.addressing.dataFamily = cfg.dataFamily)
    (tracked : Tracks env records cursor.records) :
    DynamicPreparationMatch.Matched cfg.code decls (.guard ctx site (.leaf ctx (.frameP source)))
      (result.action offset above env) cursor cursor := by
  apply PreparationMatch.Atom.ordinary
  apply ExecutionMatch.Atom.conditional
  · rw [valid.index env ctx cursor cfg.base _ site.idx result.index result.indexed]
    exact result.selected.lookup env within tracked
  · apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base
      (ports.map (ScopedPortRelocation.move offset.logical above)) valid family source
    rw [data, ScopedPortRelocation.list_move]
    change Except.map _ (ScopedLeafLowering.factors cfg ports source) = _
    rw [result.lowered]
    rfl

theorem Result.sparse_matched
    (result : Result cfg scope before.position.bindings.ports records site source)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx before cursor)
    (positive : 0 < cfg.code.k) (within : Holds env scope)
    (tracked : Tracks env records cursor.records) :
    DynamicPreparationMatch.Matched cfg.code decls (.guard ctx site (.leaf ctx (.frameP source)))
      (result.action offset above env) cursor cursor :=
  result.matched offset above env ctx cursor positive within
    ⟨valid.exact.scope.scalars, valid.exact.scope.arrays,
      valid.exact.scope.placement, valid.exact.scope.ports⟩
    valid.exact.family valid.exact.data tracked

theorem Result.replay
    (result : Result cfg scope before.position.bindings.ports records site source)
    (inputs : List Cursor)
    (valid : ∀ c ∈ inputs, ScopedSparseReplay.Invariant cfg offset above env ctx before c)
    (positive : 0 < cfg.code.k) (within : Holds env scope)
    (tracked : ∀ c ∈ inputs, Tracks env records c.records) :
    SparseReplay.Derivation cfg.code decls inputs
      (SourceExecution.expand gadgets fuel ctx (.cond site (.frameP source)))
      [.atom (result.action offset above env)] inputs := by
  rw [SourceComposition.expansion]
  apply SparseReplay.Derivation.leaf
  have unchanged (c : Cursor) :
      SparseReplay.advance (SparseReplay.gap (result.action offset above env)) c = c := by
    simp [SparseReplay.advance, SparseReplay.gap, Result.action,
      DynamicPreparationMatch.reserve]
  have identity : SparseReplay.advance (SparseReplay.gap (result.action offset above env)) = id :=
    funext unchanged
  rw [identity, List.map_id]
  induction inputs with
  | nil => exact .nil
  | cons c cs ih =>
      exact .cons
        (result.sparse_matched (valid c (by simp)) positive within (tracked c (by simp)))
        (ih (fun c member ↦ valid c (List.mem_cons_of_mem _ member))
          (fun c member ↦ tracked c (List.mem_cons_of_mem _ member)))

#verify_clean lower
#verify_clean Result.atomic
#verify_clean Result.decoding
#verify_clean Result.matched
#verify_clean Result.sparse_matched
#verify_clean Result.replay

end FormalRV.Compile.RecursiveRecordConditional
