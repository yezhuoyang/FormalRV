import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: the `L` count table

This module proves `f_tableL`: `tableOKB .L` holds of the Cain–Xu artifact's gadgets against the source
`define` table followed by the count functions (`xCX_srcDefs ++ cxCnt`), with the count parameters `countS`
and `countA`, checked by `qppm_kernel_rfl`. `Facts` assembles it with the other kernel facts of the library.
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

theorem f_tableL : tableOKB .L cxArtifact.gadgets (xCX_srcDefs ++ cxCnt) countS countA = true := by
  qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
