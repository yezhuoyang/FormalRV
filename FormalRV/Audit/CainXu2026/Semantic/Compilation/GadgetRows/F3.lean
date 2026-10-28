import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: the row table's define table

This module proves `cx_defs`: the row table's define table `xCX_defs` is the source's `define` table
`xCX_srcDefs` followed by the count functions `cxCnt`, checked by `qppm_kernel_rfl`. `Facts` assembles it
with the other kernel facts of the library.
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

/-- The row table is the source's `define` table followed by the count functions. -/
theorem cx_defs : xCX_defs = xCX_srcDefs ++ cxCnt := by qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
