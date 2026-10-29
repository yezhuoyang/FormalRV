import FormalRV.Compile.Lowering.Scoped.Record.ScopedRecordWrites

/-!
# Scoped conditional-frame emission

This module emits conditional frames from tagged record histories and prepared-port origins: `lower` produces
a `Result` whose exact selector and operands feed both syntax decoding and source replay
(`Result.instruction`, `Result.move`, `Result.action`, `Result.atomic`, `Result.decoding`, `Result.replay`).
Scalar uncertainty and unsupported retained families remain explicit errors.
-/

namespace FormalRV.Compile.ScopedConditional

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band LTarget Stmt Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment groundTarget)
open GuardedPreparationCursor (Cursor)
open LocalLowering (Config)

structure Result (cfg : Config) (ports : List ScopedPortRelocation.Export)
    (records : List ScopedRecordOrigins.Export) (site : CSite) (source : List PFactorS) where
  index : IdxExpr
  pair : Band × Nat
  target : LTarget
  indexed : SourceIndex.lower site.idx = some index
  selected : ScopedRecordOrigins.resolve site.reg index records = .ok (some pair)
  lowered : ScopedLeafLowering.factors cfg ports source = .ok target

def lower (cfg : Config) (ports : List ScopedPortRelocation.Export)
    (records : List ScopedRecordOrigins.Export) (site : CSite) (source : List PFactorS) :
    Except Unit (Result cfg ports records site source) :=
  match indexed : SourceIndex.lower site.idx with
  | none => .error ()
  | some index =>
      match selected : ScopedRecordOrigins.resolve site.reg index records with
      | .error message => .error message
      | .ok none => .error ()
      | .ok (some pair) =>
          match lowered : ScopedLeafLowering.factors cfg ports source with
          | .error message => .error message
          | .ok target => .ok ⟨index, pair, target, indexed, selected, lowered⟩

def Result.instruction (result : Result cfg ports records site source) : Stmt :=
  .condFrame [.bits .cRec result.pair.1 result.pair.2] result.target

def Result.move (result : Result cfg ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) :
    Result cfg (ports.map (ScopedPortRelocation.move offset.logical above))
      (records.map (ScopedRecordOrigins.move offset.record above)) site source :=
  ⟨result.index, ScopedRecordOrigins.movePair offset.record above result.pair,
    LogicalRelocation.target offset.logical above result.target, result.indexed, by
      rw [ScopedRecordOrigins.resolve_move, result.selected]
      rfl, by
      have accepted := result.lowered
      unfold ScopedLeafLowering.factors at accepted ⊢
      rw [ScopedPortRelocation.list_move, accepted]
      rfl⟩

theorem Result.instruction_move (result : Result cfg ports records site source)
    (offset : ProgramRelocation.Offsets) (above : Nat) :
    (result.move offset above).instruction =
      ProgramRelocation.statement offset above result.instruction := by
  rfl

def Result.action (result : Result cfg ports records site source) (env : Environment) :
    TargetExecution.Action := .conditional (result.pair.1.at env) (groundTarget env result.target)

theorem Result.atomic (result : Result cfg ports records site source) (env : Environment) :
    GuardedTargetExecution.atomic (CheckedExecution.targetContext env)
      [.stmt result.instruction] = .ok (.atom (result.action env)) := by
  simp only [GuardedTargetExecution.atomic, TargetExecution.expand, Result.instruction,
    TranslationValidation.readPrefix, TargetExecution.Context.selector,
    CheckedExecution.targetContext, ZeroFrame.band, TargetExecution.Context.target,
    ZeroFrame.target, Result.action]
  rfl

def Result.decoding (result : Result cfg ports records site source) (env : Environment)
    (gadgets : List Gadget) (fuel budget : Nat) (rest : List Prog)
    (tail : GuardedTargetExecution.Action)
    (continuation : TargetComposition.Derivation gadgets budget fuel
      (CheckedExecution.targetContext env) rest tail) :
    TargetComposition.Derivation gadgets (budget + 1) fuel (CheckedExecution.targetContext env)
      (.stmt result.instruction :: rest) (.seq (.atom (result.action env)) tail) :=
  .primitive (.conditional _ _) (result.atomic env) continuation

def Result.replay (result : Result cfg ports records site source) (env : Environment)
    (ctx : Instrument.Context) (decls : List (String × String × Nat))
    (gadgets : PPMGadgetEnv) (fuel : Nat) (before : List Cursor)
    (positive : 0 < cfg.code.k)
    (scopes : ∀ c ∈ before, FactorCompilation.Scope env ctx c cfg.base
      (ScopedPortRelocation.erase ports))
    (families : ∀ c ∈ before, c.family = "LogicalAncilla")
    (data : ∀ c ∈ before, c.addressing.dataFamily = cfg.dataFamily)
    (tracked : ∀ c ∈ before,
      RecordFamilies.Tracks env (ScopedRecordOrigins.erase records) c.records) :
    SourceComposition.Derivation cfg.code decls gadgets fuel ctx (.cond site (.frameP source))
      before [.atom (result.action env)] before := by
  apply SourceComposition.Derivation.conditionalFrame
  induction before with
  | nil => exact .nil
  | cons cursor rest ih =>
      apply List.Forall₂.cons
      · apply PreparationMatch.Atom.ordinary
        apply ExecutionMatch.Atom.conditional
        · rw [(scopes cursor (by simp)).index env ctx cursor cfg.base _ site.idx
            result.index result.indexed]
          exact ScopedRecordOrigins.lookup env site.reg result.index records cursor.records
            (tracked cursor (by simp)) result.pair result.selected
        · apply ScopedPortRelocation.list_sound cfg.code positive env ctx cursor cfg.base ports
            (scopes cursor (by simp)) (families cursor (by simp)) source result.target
          rw [data cursor (by simp)]
          exact result.lowered
      · exact ih (fun c h ↦ scopes c (by simp [h])) (fun c h ↦ families c (by simp [h]))
          (fun c h ↦ data c (by simp [h])) (fun c h ↦ tracked c (by simp [h]))

#verify_clean lower
#verify_clean Result.move
#verify_clean Result.instruction_move
#verify_clean Result.atomic
#verify_clean Result.decoding
#verify_clean Result.replay

end FormalRV.Compile.ScopedConditional
