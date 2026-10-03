import FormalRV.QParamSpecPPM.CitedAllocationSummary

/-! Repeated allocating calls inside a symbolic loop. The loop's summary is assembled from
callee summaries and allocator equations. No parent inliner or allocator reduction is used. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLayoutRegression

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics

def gadget : PPMGadget := ⟨"resource", [], .prepMagic .yState (.lit 0)⟩
def call : QParamPPMAST := .call "resource" [] MapExpr.idM
def pair : QParamPPMAST := .app call call

def one (base : GExpr) : CitedScopeSummary.Summary [gadget] 2 ⟨base, []⟩ call :=
  CitedScopeSummary.Summary.call (pg := gadget) rfl rfl
    (CitedScopeSummary.Summary.local (out := .prepMagic .yState base)
      (after := ⟨addIndex base (.lit 1), [(.lit 0, base)]⟩) rfl rfl)

def two (base : GExpr) : CitedScopeSummary.Summary [gadget] 3 ⟨base, []⟩ pair :=
  (one base).app (one (one base).after.next)

def prepare (cfg : Placement) (before : Cursor) (site : GExpr) :
    CitedAllocationSummary.Summary cfg before (.prepMagic .yState site) where
  circ := .seq (Circ.mzInto (.add cfg.ancBase site) (.add cfg.mBase before.base))
    (.seq (.H (.add cfg.ancBase site)) (sGate (.add cfg.ancBase site)))
  after := ⟨.add before.base (.lit 1), before.cmap⟩
  allocation := rfl

def allocatedPair (cfg : Placement) (before : Cursor) (site : GExpr) :
    CitedAllocationSummary.Summary cfg before (two site).out :=
  (prepare cfg before site).app
    (prepare cfg (prepare cfg before site).after (one site).after.next)

def inside : GExpr := mulIndex (loopOrdinal "i" (.lit 0)) (.lit 2)

def layout (cfg : Placement) :
    LoopLayout [gadget] 3 cfg ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ "i" (.lit 0) (.var "n") pair :=
  CitedAllocationSummary.loopLayout (two (.lit 0)) (.lit 2) rfl rfl (two inside) rfl
    (allocatedPair cfg
      ⟨.add (.lit 0) (.mul (.sub (.var "i") (.lit 0)) (.add (.lit 1) (.lit 1))), []⟩ inside)

theorem resource_width (site : GExpr) :
    mWidth (two site).out = .add (.lit 1) (.lit 1) := (two site).width

theorem loop_cursors (cfg : Placement) (n : Nat) :
    (layout cfg).after.next.eval [("n", n)] [] = 2 * n ∧
      (layout cfg).recordAfter.base.eval [("n", n)] [] = 2 * n := by
  constructor <;>
    simp [layout, CitedAllocationSummary.loopLayout, LoopLayout.after, LoopLayout.recordAfter,
      two, one, CitedScopeSummary.Summary.app, CitedScopeSummary.Summary.call,
      CitedScopeSummary.Summary.local, mWidth, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
      addIndex, mulIndex, nexpr_eval, FormalRV.Symbolic.NExpr.freeVars, Nat.mul_comm]

theorem no_private_ancilla_returns (site : GExpr) : (two site).after.names = [] := rfl

theorem zero_trip_still_checks_missing (fuel : Nat) (before : Scope) :
    IsEmpty (CitedScopeSummary.Summary [] fuel before
      (.forRange "i" (.lit 0) (.lit 0) (.call "missing" [] MapExpr.idM))) := by
  refine ⟨fun h ↦ ?_⟩
  have hs := h.scope
  cases fuel with
  | zero => simp [inlineAt] at hs
  | succ fuel => cases fuel <;> simp [inlineAt] at hs

#verify_clean layout
#verify_clean resource_width
#verify_clean loop_cursors
#verify_clean no_private_ancilla_returns
#verify_clean zero_trip_still_checks_missing

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLayoutRegression
