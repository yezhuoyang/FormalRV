import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Defs

/-!
# Cain–Xu gadget rows: coverage, budgeted rows and record-conditioned rows

This module proves three facts about the Cain–Xu row table `cxRows`: `cx_names` (coverage: a row for every
gadget of the stored library, in order, except the gadgets with no source spec, `cxBare`), `cx_budgeted`
(the rows printed with a synthesis budget are `cxIQFTRead` and `cxIQFT`) and `cx_givenRows` (the
record-conditioned rows are `cxGivenNames`). `Facts` assembles them with the other kernel facts of the
library.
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

/-- **Coverage**: the list has a row for every gadget of the stored library, in order, but
the gadgets with no source spec. -/
theorem cx_names : cxRows.map (·.g) =
    (cxArtifact.gadgets.map (·.name)).filter (fun n ↦ !cxBare.contains n) := by
  qppm_kernel_rfl

/-- The rows printed with a synthesis budget. -/
theorem cx_budgeted : (cxRows.filter (·.E.isSome)).map (·.g) = ["cxIQFTRead", "cxIQFT"] := by
  qppm_kernel_rfl

/-- The record-conditioned rows. -/
theorem cx_givenRows : (cxRows.filter (·.src.given.isSome)).map (·.g) = cxGivenNames := by
  qppm_kernel_rfl

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
