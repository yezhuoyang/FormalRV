import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs

/-!
# Gidney2025 gadget rows: formals and counts

This module proves two kernel facts about the row list `g25Rows`: `f_params` shows that each row's
formals are the parameters of the source gadget it names, and `f_counts` that the counts computed under
the pass option `compileKW false .autoOpen` equal each row's `countsExpected`.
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

theorem f_params : g25Rows.map (fun d ↦ (GadgetEnv.find g25SourceGadgets d.g).map (·.params)) =
    g25Rows.map (fun d ↦ some d.xs) := by qppm_kernel_rfl
theorem f_counts :
    g25Rows.map (countsBy (compileKW false .autoOpen) countS countA) = g25Rows.map countsExpected := by
  qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
