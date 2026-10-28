import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

/-!
# Gidney2025 gadget rows: count functions and row checks

This module proves three kernel facts: `f_cnt` shows that every entry of `g25Cnt` is a count function,
`f_body` that the bodies of the source definitions call no count function, and `f_checks` that every
row of `g25Rows` passes `rowChecks`. The checks run by `qppm_kernel_rfl`.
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

theorem f_cnt : g25Cnt.all (fun p ↦ isCnt p.1) = true := by qppm_kernel_rfl
theorem f_body : (bodyApps xG25_srcDefs).all notCnt = true := by qppm_kernel_rfl
theorem f_checks : g25Rows.all rowChecks = true := by qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
