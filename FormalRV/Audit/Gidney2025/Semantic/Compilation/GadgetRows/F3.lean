import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

/-!
# Gidney2025 gadget rows: the row table's definitions

This module proves the kernel fact `g25_defs`: the row table `xG25_defs` is the source's `define` table
`xG25_srcDefs` followed by the count functions `g25Cnt`. The check runs by `qppm_kernel_rfl`.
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

/-- The row table is the source's `define` table followed by the count functions. -/
theorem g25_defs : xG25_defs = xG25_srcDefs ++ g25Cnt := by qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
