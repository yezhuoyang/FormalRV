import FormalRV.QParamSpecPPM.ProductionDraft

/-! Probe: is the *offset-as-a-`Draft`-parameter* design reducible at the pin?

Two attempts at the draft-layer offset generalisation have been reverted. Both added a `dataOff`
FIELD to `ProductionDraft.Context`, and the second died on the guarded lane:
`GuardedProductionDraft.of_plain` consumes a plain `Draft`, and once the plain `Draft.checked`
carried a VARIABLE offset, the guarded lane's own `conditions` and `source_eq` — which mention a
literal `0` — no longer reduced.

The alternative measured here keeps `Context` untouched and makes the offset a PARAMETER of
`Draft`, which every existing client pins to `.lit 0`. That is only cheaper if the pinned form is
*definitionally* what the tree has today, so that the guarded and backward lanes see unchanged
terms. This file checks exactly that, and nothing else.

⚠ This is a measurement, not an implementation. Nothing here is used by any proof. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeDraftOffsetParameter

open FormalRV.Framework FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParam
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.ScopedProductionCore
open FormalRV.QParamSpecPPM.ScopedRunIntervals
open FormalRV.QParamSpecPPM.ProductionDraft

/-- (1) The pinned offset expression reduces to the literal the tree carries today, at an
arbitrary environment and array environment. This is what `Draft.checked`'s `off` index would
become, and it must be `0` on the nose or every downstream `rfl` breaks. -/
theorem pinned_offset_reduces (env : VarEnv) (ae : ArrEnv) :
    (GExpr.lit 0).eval env ae = 0 := rfl

/-- The placement a generalised `Draft` would build, with the offset freed. -/
def cfgAt (ctx : Context) (off : GExpr) : Placement := ⟨ctx.ab, ctx.mb, ctx.ma, off⟩

/-- (2) ★ At the pin it IS the current `Context.cfg`, definitionally. Together with (1) this says
a `Draft` carrying `(.lit 0)` produces the very `Checked … ctx.cfg … 0 …` the tree has now, so
`GuardedProductionDraft.of_plain` and the backward lane would need no proof changes — the
difference from the reverted design, where the offset became a variable they could not reduce. -/
theorem pinned_placement_is_the_current_one (ctx : Context) : cfgAt ctx (.lit 0) = ctx.cfg := rfl

/-- (3) ⚠ And the offset really can move: at a non-pin argument the placement differs, so the
parameter is not decoration. -/
theorem a_shifted_placement_differs (ctx : Context) (shift : GExpr)
    (h : ctx.cfg.dataOff ≠ shift) : cfgAt ctx shift ≠ ctx.cfg := by
  intro he
  exact h (congrArg Placement.dataOff he).symm

/-- (4) The record interval is blind to the offset — `recordStart` reads `mBase` and the cursor
only — so an embedded child keeps its parent's `lo`/`hi` and the interval bookkeeping in
`Draft` needs no change. -/
theorem recordStart_ignores_the_offset (ctx : Context) (st : Cursor) (env : VarEnv)
    (off : GExpr) :
    recordStart (cfgAt ctx off) st env ctx.ae = recordStart ctx.cfg st env ctx.ae := rfl

#verify_clean pinned_offset_reduces
#verify_clean pinned_placement_is_the_current_one
#verify_clean a_shifted_placement_differs
#verify_clean recordStart_ignores_the_offset

end FormalRV.Audit.CompilationApproximation_2026_09_05.ProbeDraftOffsetParameter
