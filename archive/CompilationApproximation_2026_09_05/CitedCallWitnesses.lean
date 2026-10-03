import FormalRV.QParamSpecPPM.CitedCallProducer
import FormalRV.QParamSpecPPM.ProductionFrontend
import FormalRV.QParamSpecPPM.ProductionConditions
import FormalRV.QParamSpecPPM.KernelSyntax

/-!
Nonvacuity checks for retained target calls. The Hadamard implementation comes from the
production compiler and consumes real preparation and measurement resources. The caller
cites its discharged local certificate. A second call starts at the first call's actual
allocation cursors; an outer gadget cites the first call without expanding either target.
These are framework witnesses, not a specification proof for Shor.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallWitnesses

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open FormalRV.QParamSpecPPM.CitedCallProducer
open FormalRV.QParamSpecPPM.ProductionConditions

def had : GadgetDef := ⟨"had", [], .H (.lit 0), ""⟩
def outer : GadgetDef := ⟨"outer", [], .call "had" [] MapExpr.idM, ""⟩
def sourceGs : GadgetEnv := [had, outer]
def hadTarget : PPMGadget :=
  ⟨"had", [], (Circ.toQParamPPMAST had.body).get (by qppm_kernel_rfl)⟩
def outerTarget : PPMGadget := ⟨"outer", [], .call "had" [] MapExpr.idM⟩
def targetGs : PPMGadgetEnv := [hadTarget, outerTarget]

def ctx : ProductionDraft.Context :=
  ⟨sourceGs, targetGs, targetGs, Synthesis.truncate, 64, [],
    64, 1, 63, .lit 1, .lit 16, .lit 63⟩

def start : Scope := ⟨.lit 0, []⟩
def records : Cursor := ⟨.lit 0, []⟩

noncomputable def first : ProductionFrontend.Generated ctx 8 records (.lit 0) had.body :=
  (ProductionFrontend.build ctx 8 records (.lit 0) had.body).get (by qppm_kernel_rfl)

theorem first_conditions : first.draft.conditions [] := by
  qppm_discharge_conditions [ctx]

theorem first_body_checked :
    Checked sourceGs targetGs targetGs [] 64 8 64 ctx.cfg [] start
      ⟨first.stage.next, first.stage.amap⟩ records first.draft.after 0 1 63
      (first.draft.lo []) (first.draft.hi []) had.body hadTarget.body (first.draft.bounds []) := by
  exact .region (by qppm_kernel_rfl) first.stage.scoping (first.checked [] first_conditions)

theorem first_call_checked :
    Checked sourceGs targetGs targetGs [] 64 9 65 ctx.cfg [] start
      ⟨first.stage.next, []⟩ records first.draft.after 0 1 63
      (first.draft.lo []) (first.draft.hi [])
      (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM) (first.draft.bounds []) := by
  exact .call (g := had) (pg := hadTarget) rfl rfl rfl rfl rfl rfl rfl
    (by decide) first_body_checked

theorem nested_call_checked :
    Checked sourceGs targetGs targetGs [] 64 10 66 ctx.cfg [] start
      ⟨first.stage.next, []⟩ records first.draft.after 0 1 63
      (first.draft.lo []) (first.draft.hi [])
      (.call "outer" [] MapExpr.idM) (.call "outer" [] MapExpr.idM)
      (first.draft.bounds []) := by
  exact .call (g := outer) (pg := outerTarget) rfl rfl rfl rfl rfl rfl rfl
    (by decide) first_call_checked

noncomputable def second :
    ProductionFrontend.Generated ctx 8 first.draft.after first.stage.next had.body :=
  (ProductionFrontend.build ctx 8 first.draft.after first.stage.next had.body).get
    (by qppm_kernel_rfl)

theorem second_conditions : second.draft.conditions [] := by
  qppm_discharge_conditions [ctx]

theorem second_body_checked :
    Checked sourceGs targetGs targetGs [] 64 8 64 ctx.cfg []
      ⟨first.stage.next, []⟩ ⟨second.stage.next, second.stage.amap⟩
      first.draft.after second.draft.after 0 1 63
      (second.draft.lo []) (second.draft.hi []) had.body hadTarget.body
      (second.draft.bounds []) := by
  exact .region (by qppm_kernel_rfl) second.stage.scoping (second.checked [] second_conditions)

theorem second_call_checked :
    Checked sourceGs targetGs targetGs [] 64 9 65 ctx.cfg []
      ⟨first.stage.next, []⟩ ⟨second.stage.next, []⟩
      first.draft.after second.draft.after 0 1 63
      (second.draft.lo []) (second.draft.hi [])
      (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM) (second.draft.bounds []) := by
  exact .call (g := had) (pg := hadTarget) rfl rfl rfl rfl rfl rfl rfl
    (by decide) second_body_checked

theorem record_intervals_join : first.draft.hi [] = second.draft.lo [] := by
  qppm_kernel_rfl

theorem two_calls_checked :
    Checked sourceGs targetGs targetGs [] 64 10 66 ctx.cfg [] start
      ⟨second.stage.next, []⟩ records second.draft.after 0 1 63
      (first.draft.lo []) (second.draft.hi [])
      (.seq (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM))
      (.app (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM))
      ((first.draft.bounds []).seq (second.draft.bounds [])) := by
  apply Checked.seq first_call_checked
  simpa only [record_intervals_join] using second_call_checked

/-- Both private pools advance. Merely accepting two calls would not test fresh allocation. -/
theorem resources_are_fresh :
    0 < first.stage.next.eval [] [] ∧
    first.stage.next.eval [] [] < second.stage.next.eval [] [] ∧
    0 < first.draft.after.base.eval [] [] ∧
    first.draft.after.base.eval [] [] < second.draft.after.base.eval [] [] := by
  decide

/-- The actual producer proves execution of the retained two-call term and derives its
compiler error. There is no source-specification or channel-equivalence premise. -/
theorem two_calls_denote :
    ∃ P S : BaseCom 64, ∃ J : DensityMat 64 → DensityMat 64,
      Denotes targetGs [] 64 66 ctx.ab ctx.mb ctx.ma []
        (.app (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM)) P ∧
      PendingCompiler.SourceAt sourceGs 10 [] 64 [] 0
        (.seq (.call "had" [] MapExpr.idM) (.call "had" [] MapExpr.idM)) S ∧
      Junk.ApproxLowersUpToJunkOn
        (RegionComposition.pool 63 (first.draft.lo []) (second.draft.hi [])) P S J
        (((first.draft.bounds []).seq (second.draft.bounds [])).error) := by
  obtain ⟨P, S, J, h⟩ := produce two_calls_checked
  exact ⟨P, S, J, h.denotes⟩

#verify_clean first_conditions
#verify_clean first_call_checked
#verify_clean nested_call_checked
#verify_clean second_conditions
#verify_clean two_calls_checked
#verify_clean resources_are_fresh
#verify_clean two_calls_denote

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallWitnesses
