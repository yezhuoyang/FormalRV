import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Defs

/-!
# GE2021 gadget rows: the row table's define table

This module proves the kernel fact `ge_defs`: the row table's define table `xGE_defs` is the source's
`define` table `xGE_srcDefs` followed by the count functions `geCnt`. The check runs by
`qppm_kernel_rfl`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.Descent.Passes.CliffordT (ctPolicy ctEps ctDepthL ctDepthT)
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.GidneyEkera2021.Compilation

/-- The row table is the source's `define` table followed by the count functions. -/
theorem ge_defs : xGE_defs = xGE_srcDefs ++ geCnt := by qppm_kernel_rfl

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
