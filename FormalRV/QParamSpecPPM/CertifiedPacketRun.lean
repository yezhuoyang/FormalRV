import FormalRV.QParamSpecPPM.CertifiedPacket
import FormalRV.QParamSpecPPM.CitedContractiveForward
import FormalRV.QParamSpecPPM.CitedRunAllocationSummary

/-! Local primitive runs derive semantic and allocation certificates from the same compiler
shape. Their complete admission conditions and proved unit bounds are preserved. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CertifiedPacket

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM
open CitedCallSemantics ContextualAllocation

noncomputable def run {ctx sf tf s0 r0 off src target} (site : GExpr)
    (s : CitedScopeSummary.Summary ctx.pgs tf s0 target)
    (closed : callFree target = true)
    (shape : ScopedCheckedRun.target site src = s.out)
    (backend : ScopedCheckedRunIntervals.backendCheck src = true) :
    Certificate ctx sf tf s0 r0 off src target where
  packet := CitedContractiveForward.runAt ctx sf tf s0 s.after r0 off site src target closed
    (by rw [show (ProductionDraft.run ctx sf r0 off site src).out = s.out from shape];
        exact s.scope)
  out := s.out
  circ := (CitedAllocationSummary.run (ctx.cfgAt off) r0 site src backend).circ
  width := s.records
  scope_eq := s.scope
  allocated := by
    simpa only [shape] using
      (CitedAllocationSummary.run (ctx.cfgAt off) r0 site src backend).allocation
  width_eq := s.width

#verify_clean run

end FormalRV.QParamSpecPPM.CertifiedPacket
