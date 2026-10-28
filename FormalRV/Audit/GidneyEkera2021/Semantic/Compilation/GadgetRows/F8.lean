import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Defs

/-!
# GE2021 gadget rows: count functions and row checks

This module proves three kernel facts: `f_cnt` shows that every entry of `geCnt` is a count function,
`f_body` that the bodies of the source definitions call no count function, and `f_checks` that every
row of `geRows` passes `rowChecks`. The checks run by `qppm_kernel_rfl`.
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

theorem f_cnt : geCnt.all (fun p ↦ isCnt p.1) = true := by qppm_kernel_rfl
theorem f_body : (bodyApps xGE_srcDefs).all notCnt = true := by qppm_kernel_rfl
theorem f_checks : geRows.all rowChecks = true := by qppm_kernel_rfl

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
