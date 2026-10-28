import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

/-!
# Gidney2025 gadget rows: transport of the source rows

This module proves the kernel fact `g25_transport` (P8): transporting the source rows `xG25_source`
along the plan `xG25_plan` gives exactly the artifact's rows `xG25_artifact`. The check runs by
`qppm_kernel_rfl`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Gidney2025.Compilation

/-- P8: the artifact's rows are the transport of the source's. -/
theorem g25_transport :
    transportAll (some programLterm) xG25_formals xG25_source xG25_plan = some xG25_artifact := by
  qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
