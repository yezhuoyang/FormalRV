import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: rotation-free library and fresh define names

This module proves two kernel facts of the Cain–Xu library: `f_quiet` (`LibRotFree` holds of the artifact's
gadgets outside the readout, `quietGadgets`) and `f_fresh` (the source and count `define` names are fresh
for the location names, `defsFreshK`). `Facts` assembles them with the other kernel facts of the library.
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

theorem f_quiet : LibRotFree cxArtifact.gadgets quietGadgets = true := by qppm_kernel_rfl
theorem f_fresh : defsFreshK (xCX_srcDefs ++ cxCnt) locNames = true := by qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
