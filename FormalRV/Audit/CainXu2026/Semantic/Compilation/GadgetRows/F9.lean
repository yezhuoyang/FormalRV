import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: parameters and expected counts

This module proves two kernel facts of the Cain–Xu row table `cxRows`: `f_params` (each row's parameters are
its source gadget's parameters in `cxSourceGadgets`) and `f_counts` (each row's counts under
`compileKW false .plainOpen` are the expected ones, `countsExpected`). `Facts` assembles them with the other
kernel facts of the library.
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

theorem f_params : cxRows.map (fun d ↦ (GadgetEnv.find cxSourceGadgets d.g).map (·.params)) =
    cxRows.map (fun d ↦ some d.xs) := by qppm_kernel_rfl
theorem f_counts : cxRows.map (countsBy (compileKW false .plainOpen) countS countA) = cxRows.map countsExpected := by
  qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
