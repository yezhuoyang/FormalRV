import FormalRV.Audit.CompilationApproximation_2026_09_05.CitedLayoutRegression

/-! Nonzero resource pitches for descending retained calls. The checks concern the actual
scope and allocator equations; they do not assert a quantum specification for magic preparation. -/

set_option autoImplicit false

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownAllocation

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamSpecPPM.CitedCallSemantics
open CitedLayoutRegression (gadget pair two one allocatedPair)

def inside : GExpr := mulIndex (.var "i") (.lit 2)

def layout (cfg : Placement) :
    DownLayout [gadget] 3 cfg ⟨.lit 0, []⟩ ⟨.lit 0, []⟩ "i" (.var "n") pair :=
  CitedAllocationSummary.downLayout (two (.lit 0)) (.lit 2) rfl rfl (two inside) rfl
    (allocatedPair cfg
      ⟨.add (.lit 0) (.mul (.var "i") (.add (.lit 1) (.lit 1))), []⟩ inside)

theorem cursors (cfg : Placement) (n k : Nat) :
    (layout cfg).inside.next.eval [("i", k), ("n", n)] [] = 2 * k ∧
      (layout cfg).recordInside.base.eval [("i", k), ("n", n)] [] = 2 * k ∧
      (layout cfg).after.next.eval [("n", n)] [] = 2 * n ∧
      (layout cfg).recordAfter.base.eval [("n", n)] [] = 2 * n := by
  simp [layout, inside, CitedAllocationSummary.downLayout, DownLayout.inside,
    DownLayout.recordInside, DownLayout.after, DownLayout.recordAfter,
    two, CitedLayoutRegression.one, CitedScopeSummary.Summary.app, CitedScopeSummary.Summary.call,
    CitedScopeSummary.Summary.local, mWidth, recordPitch, FormalRV.QParam.ExprBounds.upperBound,
    addIndex, mulIndex, nexpr_eval, FormalRV.Symbolic.NExpr.freeVars, Nat.mul_comm]

#verify_clean layout
#verify_clean cursors

end FormalRV.Audit.CompilationApproximation_2026_09_05.CitedDownAllocation
