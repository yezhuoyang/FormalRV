import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Defs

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

theorem f_params : geRows.map (fun d ↦ (GadgetEnv.find geSourceGadgets d.g).map (·.params)) =
    geRows.map (fun d ↦ some d.xs) := by qppm_kernel_rfl
theorem f_counts :
    geRows.map (countsBy (compileKW false .autoOpen) countS countA) = geRows.map countsExpected := by
  qppm_kernel_rfl

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
