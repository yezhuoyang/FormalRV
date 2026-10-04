import FormalRV.QParamSpecPPM.CitedAllocationSummary
import FormalRV.QParamSpecPPM.ScopedCheckedRunIntervals

/-! Typed allocation witnesses for local compact runs at symbolic caller positions.
The existing allocator theorem supplies existence without physical or quantum assumptions. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CitedAllocationSummary

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation
open ScopedCheckedRun (merged target)

theorem run_exists (cfg : Placement) (before : Cursor) (site : GExpr) (src : Circ)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true) :
    ∃ c, ToCirc.allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      before.base before.cmap (target site src) =
        some (c, (PrimitiveRunAllocation.after cfg before (merged src)).base,
          (PrimitiveRunAllocation.after cfg before (merged src)).cmap) := by
  obtain ⟨c, _, allocation, _, _⟩ := ScopedRunAllocation.allocated cfg before [] [] 0
    site (merged src) (ScopedCheckedRunIntervals.backend_checked src backend)
  exact ⟨c, allocation⟩

noncomputable def run (cfg : Placement) (before : Cursor) (site : GExpr) (src : Circ)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true) :
    Summary cfg before (target site src) where
  circ := Classical.choose (run_exists cfg before site src backend)
  after := PrimitiveRunAllocation.after cfg before (merged src)
  allocation := Classical.choose_spec (run_exists cfg before site src backend)

#verify_clean run_exists
#verify_clean run

end FormalRV.QParamSpecPPM.CitedAllocationSummary
