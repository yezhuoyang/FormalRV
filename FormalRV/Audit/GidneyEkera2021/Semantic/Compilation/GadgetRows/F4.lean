import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Defs

/-!
# GE2021 gadget rows: coverage, budgets and record-conditioned rows

This module proves three kernel facts about the row list `geRows`. `ge_names` shows that the list has a
row for every gadget of the stored library, in order, except the gadgets with no source spec (`geBare`);
`ge_budgeted` shows that the rows printed with a synthesis budget are `gIdealIQFT` and `gIdealIQFTRead`;
and `ge_givenRows` shows that the record-conditioned rows are exactly `geGivenNames`.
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

/-- **Coverage**: the list has a row for every gadget of the stored library, in order, but
the gadgets with no source spec. -/
theorem ge_names : geRows.map (·.g) =
    (geArtifact.gadgets.map (·.name)).filter (fun n ↦ !geBare.contains n) := by
  qppm_kernel_rfl

/-- The rows printed with a synthesis budget. -/
theorem ge_budgeted : (geRows.filter (·.E.isSome)).map (·.g) = ["gIdealIQFT", "gIdealIQFTRead"] := by
  qppm_kernel_rfl

/-- The record-conditioned rows. -/
theorem ge_givenRows : (geRows.filter (·.src.given.isSome)).map (·.g) = geGivenNames := by
  qppm_kernel_rfl

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
