import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

/-!
# Gidney2025 gadget rows: coverage, budgets and record-conditioned rows

This module proves three kernel facts about the row list `g25Rows`. `g25_names` shows that the list has a
row for every gadget of the stored library, in order, except the gadgets with no source spec;
`g25_budgeted` shows that `gGradientPrep` is the only row printed with a synthesis budget; and
`g25_givenRows` shows that the record-conditioned rows are exactly `g25GivenNames`.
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

/-- **Coverage**: the list has a row for every gadget of the stored library, in order, but
the gadgets with no source spec. -/
theorem g25_names : g25Rows.map (·.g) =
    (g25Artifact.gadgets.map (·.name)).filter (fun n ↦ !g25Bare.contains n) := by
  qppm_kernel_rfl

/-- The rows printed with a synthesis budget. -/
theorem g25_budgeted : (g25Rows.filter (·.E.isSome)).map (·.g) = ["gGradientPrep"] := by
  qppm_kernel_rfl

/-- The record-conditioned rows. -/
theorem g25_givenRows : (g25Rows.filter (·.src.given.isSome)).map (·.g) = g25GivenNames := by
  qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
