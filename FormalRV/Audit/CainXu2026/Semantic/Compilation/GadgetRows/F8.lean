import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: count functions and row checks

This module proves three kernel facts of the Cain–Xu library: `f_cnt` (every entry of `cxCnt` is a count
function), `f_body` (no source `define` body applies a count function) and `f_checks` (every row of `cxRows`
passes `rowChecks`). `Facts` assembles them with the other kernel facts of the library.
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

theorem f_cnt : cxCnt.all (fun p ↦ isCnt p.1) = true := by qppm_kernel_rfl
theorem f_body : (bodyApps xCX_srcDefs).all notCnt = true := by qppm_kernel_rfl
theorem f_checks : cxRows.all rowChecks = true := by qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
