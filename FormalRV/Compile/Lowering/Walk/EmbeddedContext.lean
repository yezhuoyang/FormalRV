import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringContext
import FormalRV.Compile.Execution.Dynamic.DynamicReplay

/-!
# Entering and leaving a source embedding

This module enters and leaves a source embedding without changing ancilla or record namespaces:
`Config.embedded` shifts the configuration, and `Invariant.embedded` and `Invariant.unembedded` carry the
local lowering invariant in and out. Every replay exit has an entry: `DynamicReplay.Plan.empty` and
`DynamicReplay.Plan.origin` show that an empty input cannot manufacture branch cursors.
-/

namespace FormalRV.Compile

open FormalRV.QParamPPM FormalRV.QEC.Parametric
open TranslationValidation (Environment)

variable {code : FormalRV.QParamQEC.Syntax.CodeBlock}

theorem DynamicReplay.Plan.empty (plan : Plan code decls before source target after)
    (empty : before = []) : after = [] := by
  induction plan with
  | skip => exact empty
  | leaf matched =>
      rw [empty] at matched
      cases matched
      rfl
  | seq first second firstIH secondIH => exact secondIH (firstIH empty)
  | guard inside selector insideIH => simp [insideIH empty, empty]

theorem DynamicReplay.Plan.origin (plan : Plan code decls before source target after)
    (member : cursor ∈ after) : ∃ original, original ∈ before := by
  cases before with
  | nil => simp [plan.empty rfl] at member
  | cons first rest => exact ⟨first, by simp⟩

namespace LocalLowering

def Config.embedded (cfg : Config) (offset : IdxExpr) : Config :=
  { cfg with base := .add cfg.base offset }

theorem Invariant.embedded {index : IdxExpr} (valid : Invariant cfg env ctx state cursor)
    (indexed : SourceIndex.lower offset = some index) :
    Invariant (cfg.embedded index) env (ctx.embedded offset) state cursor := by
  refine ⟨⟨⟨valid.bindings.scope.scalars, valid.bindings.scope.arrays, ?_,
    valid.bindings.scope.ports⟩, valid.bindings.records, valid.bindings.reserved⟩,
    valid.family, valid.dataFamily, valid.recordCeiling, valid.physicalFloor,
    valid.syndromeFloor, valid.recordFloor, valid.names⟩
  simpa only [Config.embedded, Environment.eval, nexpr_eval, valid.index _ _ indexed] using!
    AffinePlacement.embedded ctx (env.eval cfg.base) offset valid.bindings.scope.placement

theorem Invariant.unembedded {index : IdxExpr}
    (valid : Invariant (cfg.embedded index) env (ctx.embedded offset) state cursor)
    (placed : AffinePlacement.AtBase ctx (env.eval cfg.base)) :
    Invariant cfg env ctx state cursor :=
  ⟨⟨⟨valid.bindings.scope.scalars, valid.bindings.scope.arrays, placed,
    valid.bindings.scope.ports⟩, valid.bindings.records, valid.bindings.reserved⟩,
    valid.family, valid.dataFamily, valid.recordCeiling, valid.physicalFloor,
    valid.syndromeFloor, valid.recordFloor, valid.names⟩

end LocalLowering

#verify_clean DynamicReplay.Plan.empty
#verify_clean DynamicReplay.Plan.origin
#verify_clean LocalLowering.Invariant.embedded
#verify_clean LocalLowering.Invariant.unembedded

end FormalRV.Compile
