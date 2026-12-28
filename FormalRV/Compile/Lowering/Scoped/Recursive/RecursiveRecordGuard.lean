import FormalRV.Compile.Lowering.Scoped.Recursive.RecursiveRecordConditional

/-!
# Runtime guards over recursive record histories

Runtime guards resolve their selector against recursive histories. `lower` produces a `Result` whose
resolved band is already placed (`Result.lookup`), and the guard syntax `Result.program` retains its
body without expanding any parametric loops; `Result.decoding` decodes it.
-/

namespace FormalRV.Compile.RecursiveRecordGuard

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax (Band Prog Gadget)
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment)
open RecursiveRecordSummary (Summary Tracks)

structure Result (scope : List SymbolicSelectorRange.Bound) (records : Summary) (site : CSite) where
  index : IdxExpr
  band : Band
  indexed : SourceIndex.lower site.idx = some index
  selected : RecursiveRecordSelector.Read scope site.reg index [] records (some band)

def lower (scope : List SymbolicSelectorRange.Bound) (records : Summary) (site : CSite) :
    Except Unit (Result scope records site) := do
  match indexed : SourceIndex.lower site.idx with
  | none => .error ()
  | some index =>
      let ⟨some band, selected⟩ ← RecursiveRecordSelector.resolve scope site.reg index [] records
        | .error ()
      return ⟨index, RecordBandNormalization.band band, indexed, .normalized selected⟩

def Result.program (result : Result scope records site) (body : List Prog) : Prog :=
  .guard [.bits .cRec result.band 0] (ScopedControlLowering.pack body)

theorem Result.lookup (result : Result scope records site)
    (valid : ScopedSparseReplay.Invariant cfg offset above env ctx before cursor)
    (held : SymbolicSelectorRange.Holds env scope) (tracked : Tracks env records cursor.records) :
    cursor.records.lookup site.reg (ctx.index site.idx) = some (result.band.at env) := by
  rw [valid.exact.scope.index _ _ _ _ _ _ _ result.indexed]
  exact result.selected.lookup env held tracked

noncomputable def Result.decoding (result : Result scope records site) (env : Environment)
    (inside : TargetComposition.Derivation gadgets budget fuel (CheckedExecution.targetContext env)
      body tree) :
    TargetComposition.Derivation gadgets (budget + 2) fuel (CheckedExecution.targetContext env)
      [result.program body] (.seq (.guard [result.band.at env] tree) .skip) := by
  apply TargetComposition.Derivation.guard
  · simp [CheckedExecution.targetContext, TargetExecution.Context.selector, ZeroFrame.band,
      Except.pure, Pure.pure, Except.bind, Bind.bind]
  · rw [ScopedControlLowering.pack_spine, ScopedControlLowering.normalized inside]
    exact TargetContinuation.budget inside 1
  · exact .nil

#verify_clean lower
#verify_clean Result.lookup
#verify_clean Result.decoding

end FormalRV.Compile.RecursiveRecordGuard
