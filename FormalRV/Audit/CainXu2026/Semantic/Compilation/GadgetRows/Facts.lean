import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F2
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F3
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F4
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F5
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F6
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F7
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F8
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F9
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.F10

/-!
# CainXu2026 library kernel facts

This module assembles the kernel facts proved in `F2` to `F10` into `cx_facts`, the `LibFactsBy` bundle that
the library row theorem takes for the CainXu2026 library, and checks each assembled fact with
`#verify_clean`.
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

/-- **The CainXu2026 library's facts.** -/
theorem cx_facts : LibFactsBy (compileKW false .plainOpen) cxSourceGadgets cxArtifact.gadgets xCX_srcDefs cxCnt countS countA
    quietGadgets cxRows :=
  ⟨f_tableL, f_tableT, f_quiet, f_fresh, f_cnt, f_body, f_checks, f_params, f_counts, f_zero⟩

#verify_clean cx_transport
#verify_clean cx_defs
#verify_clean cx_names
#verify_clean cx_budgeted
#verify_clean cx_givenRows
#verify_clean cx_facts

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
