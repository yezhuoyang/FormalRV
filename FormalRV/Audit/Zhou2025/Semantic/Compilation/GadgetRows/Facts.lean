import FormalRV.Descent.Passes.LibRows
import FormalRV.Audit.Zhou2025.Semantic.Compilation.GadgetRows.Rows
import FormalRV.Audit.Zhou2025.Semantic.Compilation.PrintedSpec

/-!
# Zhou2025: the gadget rows of the artifact and the library's kernel facts

The rows are every gadget row of the artifact (`zhRows`: the 40 GE2021 members and the driver
`zhRecycled`); every gadget has a source spec.  The source library is the parsed source
(`zhSourceGadgets`), compiled with the auto-corrected Toffoli form (`compileKW false .autoOpen`).  The count and quiet
tables are the printed specification's (GE2021's `countS`, `countA`; `PrintedSpec.quietGadgets`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Zhou2025.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Zhou2025.Compilation
open FormalRV.Audit.GidneyEkera2021.Compilation (countS countA)

/-- ★ **The artifact's gadget rows.** -/
abbrev zhRows : List GRow := gadgetRows xZH_formals xZH_source xZH_plan xZH_artifact

/-- The count functions of the row table. -/
abbrev zhCnt : DefEnv := xZH_defs.drop xZH_srcDefs.length

/-- The record-conditioned rows (`given`). -/
def zhGivenNames : List String := []

/-- The gadgets with no source spec (`ensures unspecified within …`): no row in the list. -/
def zhBare : List String := []

/-- P8: the artifact's rows are the transport of the source's. -/
theorem zh_transport :
    transportAll (some programLterm) xZH_formals xZH_source xZH_plan = some xZH_artifact := by
  qppm_kernel_rfl

theorem zh_defs : xZH_defs = xZH_srcDefs ++ zhCnt := by qppm_kernel_rfl

/-- ★ **Coverage**: the list has a row for every gadget of the stored library, in order, but the
gadgets with no source spec. -/
theorem zh_names : zhRows.map (·.g) =
    (zhArtifact.gadgets.map (·.name)).filter (fun n ↦ !zhBare.contains n) := by
  qppm_kernel_rfl

/-- The rows printed with a synthesis budget. -/
theorem zh_budgeted : (zhRows.filter (·.E.isSome)).map (·.g) = ["zhRecycled"] := by
  qppm_kernel_rfl

/-- The record-conditioned rows. -/
theorem zh_givenRows : (zhRows.filter (·.src.given.isSome)).map (·.g) = zhGivenNames := by
  qppm_kernel_rfl

theorem f_tableL : tableOKB .L zhArtifact.gadgets (xZH_srcDefs ++ zhCnt) countS countA = true := by
  qppm_kernel_rfl

theorem f_tableT : tableOKB .T zhArtifact.gadgets (xZH_srcDefs ++ zhCnt) countS countA = true := by
  qppm_kernel_rfl

theorem f_fresh : defsFreshK (xZH_srcDefs ++ zhCnt) locNames = true := by qppm_kernel_rfl

theorem f_cnt : zhCnt.all (fun p ↦ isCnt p.1) = true := by qppm_kernel_rfl

theorem f_body : (bodyApps xZH_srcDefs).all notCnt = true := by qppm_kernel_rfl

theorem f_checks : zhRows.all rowChecks = true := by qppm_kernel_rfl

theorem f_params : zhRows.map (fun d ↦ (GadgetEnv.find zhSourceGadgets d.g).map (·.params)) =
    zhRows.map (fun d ↦ some d.xs) := by
  qppm_kernel_rfl

theorem f_counts :
    zhRows.map (countsBy (compileKW false .autoOpen) countS countA) = zhRows.map countsExpected := by
  qppm_kernel_rfl

theorem f_zero : (quietRows zhRows).map (requestBy (compileKW false .autoOpen) zhArtifact.gadgets
    quietGadgets) = (quietRows zhRows).map (fun _ ↦ some (some .zero)) := by
  qppm_kernel_rfl

/-- ★★ **The Zhou2025 library's facts.** -/
theorem zh_facts : LibFactsBy (compileKW false .autoOpen) zhSourceGadgets zhArtifact.gadgets
    xZH_srcDefs zhCnt countS countA quietGadgets zhRows :=
  ⟨f_tableL, f_tableT, quiet_lib, f_fresh, f_cnt, f_body, f_checks, f_params, f_counts, f_zero⟩

#verify_clean zh_transport
#verify_clean zh_defs
#verify_clean zh_names
#verify_clean zh_budgeted
#verify_clean zh_givenRows
#verify_clean zh_facts

end FormalRV.Audit.Zhou2025.Compilation.GadgetRows
