import FormalRV.Audit.CompilationApproximation_2026_09_05.LookupCallerData
import FormalRV.Audit.CompilationApproximation_2026_09_05.QromParsedSpatial

/-! Root specialization preserves the original source execution at its bound parameter
environment. Clients reuse their original QParam proof without proving a specialized program. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.LookupOriginalSource

open FormalRV.Framework FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamSpecPPM
open QromTargetParameters QromSourceCallFacts LookupCallerData

theorem elaboration (sf : Nat) (ae : ArrEnv) (p : Parameters) :
    elabAt sources ae (sf+2) (QromParsedSpatial.values (rootParameters p))
      (root.substE p.sigma) =
    elabAt sources ae (sf+2) (QromParsedSpatial.values (rootParameters p)) root := by
  rw [root_source,root_shape]
  simp only [elab_seq,elab_X]
  rw [elab_call_idM sources ae sf _ source_coherent _ rfl rfl,
    elab_call_idM sources ae sf _ source_coherent _ rfl rfl]
  have hz : value (Index.lit 0) = 0 := rfl
  have hc : value (Index.add p.ctl (.lit 1)) = value p.ctl+1 := rfl
  simp [args,rootParameters,LookupCallerData.segment,QromParsedSpatial.values,nexpr_eval,hz,hc]

theorem execution {sf dim : Nat} {ae : ArrEnv} {p : Parameters} {S : BaseCom dim}
    (h : PendingCompiler.SourceAt sources (sf+2) ae dim
      (QromParsedSpatial.values (rootParameters p)) 0 (root.substE p.sigma) S) :
    PendingCompiler.SourceAt sources (sf+2) ae dim
      (QromParsedSpatial.values (rootParameters p)) 0 root S := by
  unfold PendingCompiler.SourceAt at h ⊢
  rwa [elaboration] at h

#verify_clean elaboration
#verify_clean execution

end FormalRV.Audit.CompilationApproximation_2026_09_05.LookupOriginalSource
