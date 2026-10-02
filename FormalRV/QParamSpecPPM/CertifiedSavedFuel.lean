import FormalRV.QParamSpecPPM.CertifiedSavedFrontend
import FormalRV.QParamSpecPPM.CertifiedFuel

/-! Raise the expansion limits of a checked saved artifact without compiling it again.
The saved syntax, physical conditions, allocation state and complete error bounds are retained. -/

set_option autoImplicit false
namespace FormalRV.QParamSpecPPM.CertifiedSavedFrontend

def Generated.increaseFuel {ctx sf src rawGs saved}
    (g : Generated ctx sf src rawGs saved) (sf' tf' : Nat)
    (ground : FormalRV.QParam.groundAfter ctx.gs sf src = true)
    (sourceLe : sf ≤ sf') (targetLe : ctx.tf ≤ tf') :
    Generated { ctx with tf := tf' } sf' src rawGs saved where
  compiled := g.compiled
  artifact := g.artifact
  library := g.library
  resolved := g.resolved
  resolution := g.resolution
  certificate := CertifiedContext.withDefaultFuel
    (CertifiedFuel.increase g.certificate ground sourceLe targetLe) tf'

theorem Generated.increaseFuel_conditions {ctx sf src rawGs saved}
    (g : Generated ctx sf src rawGs saved) (sf' tf' : Nat) (ground sourceLe targetLe) :
    (g.increaseFuel sf' tf' ground sourceLe targetLe).draft.conditions =
      g.draft.conditions := rfl

theorem Generated.increaseFuel_bounds {ctx sf src rawGs saved}
    (g : Generated ctx sf src rawGs saved) (sf' tf' : Nat) (ground sourceLe targetLe) :
    (g.increaseFuel sf' tf' ground sourceLe targetLe).draft.bounds = g.draft.bounds := rfl

#verify_clean Generated.increaseFuel
#verify_clean Generated.increaseFuel_conditions
#verify_clean Generated.increaseFuel_bounds
end FormalRV.QParamSpecPPM.CertifiedSavedFrontend
