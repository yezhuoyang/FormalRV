import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F2
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F3
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F4
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F5
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F6
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F7
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F8
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F9
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.F10

/-!
# Gidney2025 library kernel facts

This module assembles the kernel facts proved in `F2` to `F10` into `g25_facts`, the `LibFactsBy` bundle
that the library row theorem takes for the Gidney2025 library, and checks each assembled fact with
`#verify_clean`.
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

/-- **The Gidney2025 library's facts.** -/
theorem g25_facts : LibFactsBy (compileKW false .autoOpen) g25SourceGadgets g25Artifact.gadgets
    xG25_srcDefs g25Cnt countS countA quietGadgets g25Rows :=
  ⟨f_tableL, f_tableT, f_quiet, f_fresh, f_cnt, f_body, f_checks, f_params, f_counts, f_zero⟩

#verify_clean g25_transport
#verify_clean g25_defs
#verify_clean g25_names
#verify_clean g25_budgeted
#verify_clean g25_givenRows
#verify_clean g25_facts

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
