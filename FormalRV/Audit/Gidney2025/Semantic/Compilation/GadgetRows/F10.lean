import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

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

theorem f_zero :
    (quietRows g25Rows).map (requestBy (compileKW false .autoOpen) g25Artifact.gadgets quietGadgets) =
    (quietRows g25Rows).map (fun _ ↦ some (some .zero)) := by qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
