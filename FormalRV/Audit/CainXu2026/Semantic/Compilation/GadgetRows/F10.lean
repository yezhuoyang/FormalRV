import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: no synthesis request outside the readout

This module proves `f_zero`: every quiet row of `cxRows` (`quietRows`) requests a zero synthesis budget when
compiled with `compileKW false .plainOpen` against the artifact's gadgets and `quietGadgets`. `Facts`
assembles it with the other kernel facts of the library.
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

theorem f_zero : (quietRows cxRows).map (requestBy (compileKW false .plainOpen) cxArtifact.gadgets quietGadgets) =
    (quietRows cxRows).map (fun _ ↦ some (some .zero)) := by qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
