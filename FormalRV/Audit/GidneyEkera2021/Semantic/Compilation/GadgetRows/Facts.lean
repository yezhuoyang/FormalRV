import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F2
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F3
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F4
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F5
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F6
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F7
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F8
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F9
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.F10

/-!
# GE2021 library kernel facts

This module assembles the kernel facts proved in `F2` to `F10` into `ge_facts`, the `LibFactsBy` bundle that
the library row theorem takes for the GE2021 library, and checks each assembled fact with `#verify_clean`.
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

/-- **The GE2021 library's facts.** -/
theorem ge_facts : LibFactsBy (compileKW false .autoOpen) geSourceGadgets geArtifact.gadgets
    xGE_srcDefs geCnt countS countA quietGadgets geRows :=
  ⟨f_tableL, f_tableT, f_quiet, f_fresh, f_cnt, f_body, f_checks, f_params, f_counts, f_zero⟩

#verify_clean ge_transport
#verify_clean ge_defs
#verify_clean ge_names
#verify_clean ge_budgeted
#verify_clean ge_givenRows
#verify_clean ge_facts

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
