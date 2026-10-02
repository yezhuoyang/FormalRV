import FormalRV.QParamSpecPPM.CitedCallSemantics
import FormalRV.QParamSpecPPM.RetainedFramePacket
import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Controls for lookup, argument substitution, nonzero embedding and zero-trip loops.
These check the semantic relation itself, independently of compiler success. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallControls

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics

def xGadget : PPMGadget := ⟨"x", ["wire"], .frameP [⟨.var "wire", .x, .q⟩]⟩
def cfg : Placement := ⟨.lit 5, .lit 6, .lit 7, .lit 0⟩
def scope : Scope := ⟨.lit 0, []⟩
def cursor : Cursor := ⟨.lit 0, []⟩

theorem argument_selects_wire (q : Nat) :
    Runs [xGadget] [] 8 2 cfg [] scope scope cursor cursor
      (.call "x" [.lit q] MapExpr.idM) (Com.embedU (BaseUCom.X q)) := by
  apply Runs.call (pg := xGadget) rfl rfl
  apply Runs.region (out := .frameP [⟨.lit q, .x, .q⟩]) rfl rfl
  simpa [RetainedFramePacket.Recipe.command, cfg, nexpr_eval] using
    (RetainedFramePacket.Recipe.x (.lit q)).allocated cfg cursor [] 8 []

theorem embedding_adds_offset :
    Runs [xGadget] [] 8 3 cfg [] scope scope cursor cursor
      (.embed (.lit 2) (.call "x" [.lit 1] MapExpr.idM))
      (Com.embedU (BaseUCom.X 3)) := by
  apply Runs.embed
  apply Runs.call (pg := xGadget) rfl rfl
  exact .region rfl rfl ((RetainedFramePacket.Recipe.x (.lit 1)).allocated
    { cfg with dataOff := .add cfg.dataOff (.lit 2) } cursor [] 8 [])

theorem wrong_name_refused (fuel : Nat) (C : BaseCom 8) :
    ¬ Denotes [xGadget] [] 8 fuel cfg.ancBase cfg.mBase cfg.measAnc []
      (.call "missing" [.lit 1] MapExpr.idM) C := by
  rintro ⟨s, r, h⟩
  exact Runs.missing_call (by rfl) h

theorem wrong_arity_refused (fuel : Nat) (C : BaseCom 8) :
    ¬ Denotes [xGadget] [] 8 fuel cfg.ancBase cfg.mBase cfg.measAnc []
      (.call "x" [] MapExpr.idM) C := by
  rintro ⟨s, r, h⟩
  exact Runs.wrong_arity (pg := xGadget) rfl (by decide) h

/-- An empty loop cannot conceal a missing callee from the unconditional layout check. -/
theorem zero_trip_missing_refused (fuel : Nat) (C : BaseCom 8) :
    ¬ Denotes [] [] 8 fuel cfg.ancBase cfg.mBase cfg.measAnc []
      (.forRange "i" (.lit 0) (.lit 0) (.call "missing" [] MapExpr.idM)) C := by
  rintro ⟨s, r, h⟩
  obtain ⟨out, hs, _⟩ := h.sound
  cases fuel with
  | zero => simp [ScopedCalls.inlineAt] at hs
  | succ fuel => cases fuel <;> simp [ScopedCalls.inlineAt] at hs

def loopBodySummary : CitedScopeSummary.Summary [xGadget] 2 scope
    (.call "x" [.var "i"] MapExpr.idM) :=
  CitedScopeSummary.Summary.call (pg := xGadget) rfl rfl
    (CitedScopeSummary.Summary.local (out := .frameP [⟨.var "i", .x, .q⟩])
      (after := scope) rfl rfl)

def loopLayout (n : Nat) :
    LoopLayout [xGadget] 2 cfg scope cursor "i" (.lit 0) (.lit n)
      (.call "x" [.var "i"] MapExpr.idM) :=
  CitedAllocationSummary.loopLayout loopBodySummary (.lit 0) rfl rfl loopBodySummary rfl
    ⟨ToCirc.frameCirc cfg.ancBase cfg.dataOff [⟨.var "i", .x, .q⟩],
      ⟨.add (.lit 0) (.mul (.sub (.var "i") (.lit 0)) (.lit 0)), []⟩, rfl⟩

/-- The runtime binder is substituted into each call, including for a symbolic trip count. -/
theorem loop_calls (n : Nat) :
    Denotes [xGadget] [] 8 3 cfg.ancBase cfg.mBase cfg.measAnc []
      (.forRange "i" (.lit 0) (.lit n) (.call "x" [.var "i"] MapExpr.idM))
      ((List.range n).foldl (fun C k ↦ Com.useq C (Com.embedU (BaseUCom.X k))) Com.cskip) := by
  refine ⟨(loopLayout n).after, (loopLayout n).recordAfter,
    Runs.forRange (fun k ↦ Com.embedU (BaseUCom.X k)) (loopLayout n) ?_⟩
  intro k hk
  apply Runs.call (pg := xGadget) rfl rfl
  apply Runs.region (out := .frameP [⟨.var "i", .x, .q⟩]) rfl rfl
  simpa [RetainedFramePacket.Recipe.command, cfg, nexpr_eval] using
    (RetainedFramePacket.Recipe.x (.var "i")).allocated cfg (loopLayout n).recordInside
      [] 8 [("i", 0 + k)]

#verify_clean argument_selects_wire
#verify_clean embedding_adds_offset
#verify_clean wrong_name_refused
#verify_clean wrong_arity_refused
#verify_clean zero_trip_missing_refused
#verify_clean loop_calls

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedCallControls
