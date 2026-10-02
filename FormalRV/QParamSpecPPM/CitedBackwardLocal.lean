import FormalRV.QParamSpecPPM.CitedBackwardDraft
import FormalRV.QParamSpecPPM.BackwardProductionFrontend
import FormalRV.QParamSpecPPM.CitedCallFrontend
import FormalRV.QParamSpecPPM.CitedBackwardRun

/-! Reuse existing local backward producers when no retained guard invariant is needed.
Both syntaxes must be call-free before the old producer is invoked. Its actual scoped output
is checked, and absence of retained guards is a generated obligation, never an assumption. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedBackwardLocal

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.ProductionDraft (Context)

/-- Empty guard lists remove only the vacuous guard conditions, preserving all other fields. -/
theorem unguarded {dim D R M lo hi P S J e K L B}
    (h : GuardedRegionBackward.Capsule dim D R M lo hi [] P S J e K L B) :
    ApproximateRegionBackward.Capsule dim D R M lo hi P S J e K L B where
  ordered := h.ordered
  record_after := h.record_after
  record_before := h.record_before
  syndrome_lt := h.syndrome_lt
  lowering := h.lowering
  source_fresh := h.source_fresh
  commutes C hc := h.commutes C hc (by simp [GuardedRegionComposition.ReadsOnly])
  preserves_future := h.preserves_future
  command_preserves := h.command_preserves
  frame data hd ρ hc := h.frame data hd ρ hc (by simp [GuardedRegionComposition.ClassicalOn])
  resource_local U hu := h.resource_local U hu (by simp [GuardedRegionComposition.GuardCommutes])
  error_nonneg := h.error_nonneg
  target_amp_nonneg := h.target_amp_nonneg
  ideal_amp_nonneg := h.ideal_amp_nonneg
  junk_amp_nonneg := h.junk_amp_nonneg
  target_bound := h.target_bound
  ideal_lipschitz := h.ideal_lipschitz
  junk_lipschitz := h.junk_lipschitz
  record_floor := h.record_floor
  floor_after_data := h.floor_after_data
  preserves_past := h.preserves_past
  command_preserves_past := h.command_preserves_past

def ofLocal {ctx sf tf s0 r0 src target}
    (d : BackwardProductionDraft.Draft ctx sf r0 src) (s1 : Scope)
    (closed : callFree target = true)
    (scope : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target =
      some (d.out, s1.next, s1.names)) :
    CitedBackwardDraft.Draft ctx sf tf s0 r0 (.lit 0) src target where
  after := s1
  records := d.after
  lo := d.lo
  hi := d.hi
  bounds := d.bounds
  conditions env := d.conditions env ∧ d.guards env = []
  isExact := d.isExact
  error_zero := d.error_zero
  produced env h := by
    obtain ⟨P, S, J, hp⟩ := d.backward env h.1
    have region := hp.region
    rw [h.2] at region
    exact ⟨P, S, J, hp.source, .region closed scope hp.allocated, unguarded region⟩

/-- Offset-aware compact-run fallback. Unsupported backends and mismatched scoped syntax
refuse before a draft is returned; physical admission remains in its generated conditions. -/
noncomputable def buildRun (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target) :=
  if !CitedCallFrontend.sourceCallFree src then none else
  if !ProductionFrontend.coherent src then none else
  if !ScopedCheckedRunIntervals.backendCheck src then none else
  if closed : callFree target = true then
    match hs : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target with
    | none => none
    | some (out, next, names) =>
      if he : ScopedCheckedRun.target s0.next src = out then
        some (CitedBackwardDraft.runAt ctx sf tf s0 ⟨next, names⟩ r0 off s0.next src target
          closed (by change _ = some (ScopedCheckedRun.target s0.next src, _, _)
                     rw [he]; exact hs))
      else none
  else none

noncomputable def build (ctx : Context) (sf tf : Nat) (s0 : Scope) (r0 : Cursor)
    (off : GExpr) (src : Circ) (target : QParamPPMAST) :
    Option (CitedBackwardDraft.Draft ctx sf tf s0 r0 off src target) :=
  if hoff : off = .lit 0 then
    if !CitedCallFrontend.sourceCallFree src then none else
    if closed : callFree target = true then
      match hs : ScopedCalls.inlineAt ctx.pgs tf s0.next s0.names target with
      | none => none
      | some (out, next, names) => do
        let d ← BackwardProductionFrontend.buildDraft ctx sf r0 s0.next src (some (out, next))
        if he : d.out = out then
          some (by cases hoff; exact ofLocal d ⟨next, names⟩ closed (by rw [he]; exact hs))
        else none
    else none
  else buildRun ctx sf tf s0 r0 off src target

#verify_clean unguarded
#verify_clean ofLocal
#verify_clean buildRun
#verify_clean build

end FormalRV.QParamSpecPPM.CitedBackwardLocal
