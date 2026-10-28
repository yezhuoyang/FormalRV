import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: the artifact's rows are the transported source rows

This module proves `cx_transport`: the transport of the Cain–Xu source rows (`xCX_source` under `xCX_plan`)
is the artifact's row table `xCX_artifact`, checked by `qppm_kernel_rfl`. `Facts` assembles it with the
other kernel facts of the library.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.CainXu2026.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.CainXu2026.Compilation

/-- P8: the artifact's rows are the transport of the source's. -/
theorem cx_transport :
    transportAll (some programLterm) xCX_formals xCX_source xCX_plan = some xCX_artifact := by
  qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
