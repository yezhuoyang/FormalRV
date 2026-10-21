import FormalRV.Descent.Passes.LibRows
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.GadgetRows.Rows
import FormalRV.Audit.Jacinto2026.Semantic.Compilation.PrintedSpec

/-!
# Jacinto2026: the gadget rows of the artifact and the library's kernel facts

The rows are the artifact's gadget rows with a source spec (`jcRows`: `hadamards`, `jcRecycled`,
`jcMultiplyAdd`, `jcAdder`); the other 24 gadgets are printed `ensures unspecified` and have no
row.  The source library the rows are read against is the inlined source (`jcInlinedGadgets`),
the one the stored artifact is the compilation of; map inlining changes no spec block.  The count
and quiet tables are the printed specification's (`PrintedSpec.countS`, `countA`,
`quietGadgets`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Jacinto2026.Compilation.GadgetRows

open FormalRV.Shor.Program.GateLang FormalRV.QParam FormalRV.QParamPPM FormalRV.Descent.Passes
open FormalRV.Descent.Passes.SpecText
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Descent.Passes.GadgetRowGiven FormalRV.Descent.Passes.LibRows
open FormalRV.Audit.Jacinto2026.Compilation

/-- ★ **The artifact's gadget rows.** -/
abbrev jcRows : List GRow := gadgetRows xJC_formals xJC_source xJC_plan xJC_artifact

/-- The count functions of the row table. -/
abbrev jcCnt : DefEnv := xJC_defs.drop xJC_srcDefs.length

/-- The record-conditioned rows (`given`). -/
def jcGivenNames : List String := []

/-- The gadgets with no source spec (`ensures unspecified within …`): no row in the list. -/
def jcBare : List String :=
  ["gidneyForward", "gidneyForwardProp", "gidneyFirst", "gidneyInterior", "gidneyLast",
    "finalCxCascade", "gidneyMeasReverse", "gidneyMeasLastRev", "gidneyMeasInteriorRev",
    "gidneyMeasFirstRev", "jcMultiplication", "jcMultiplyAddFull", "jcLookupAdd", "jcLookup",
    "jcQROM", "jcCarryTail", "jcUnlookup", "jcMeasureX", "jcUnaryInit", "jcUnaryDeinit",
    "jcCosetInit", "jcScCtrlAddConst", "jcScUncompute", "jcScComparePhase"]

/-- P8: the artifact's rows are the transport of the source's. -/
theorem jc_transport :
    transportAll (some programLterm) xJC_formals xJC_source xJC_plan = some xJC_artifact := by
  qppm_kernel_rfl

theorem jc_defs : xJC_defs = xJC_srcDefs ++ jcCnt := by qppm_kernel_rfl

/-- ★ **Coverage**: the list has a row for every gadget of the stored library, in order, but the
gadgets with no source spec. -/
theorem jc_names : jcRows.map (·.g) =
    (jcArtifact.gadgets.map (·.name)).filter (fun n ↦ !jcBare.contains n) := by
  qppm_kernel_rfl

/-- The rows printed with a synthesis budget. -/
theorem jc_budgeted : (jcRows.filter (·.E.isSome)).map (·.g) = ["jcRecycled"] := by
  qppm_kernel_rfl

/-- The record-conditioned rows. -/
theorem jc_givenRows : (jcRows.filter (·.src.given.isSome)).map (·.g) = jcGivenNames := by
  qppm_kernel_rfl

theorem f_tableL : tableOKB .L jcArtifact.gadgets (xJC_srcDefs ++ jcCnt) countS countA = true := by
  qppm_kernel_rfl

theorem f_tableT : tableOKB .T jcArtifact.gadgets (xJC_srcDefs ++ jcCnt) countS countA = true := by
  qppm_kernel_rfl

theorem f_fresh : defsFreshK (xJC_srcDefs ++ jcCnt) locNames = true := by qppm_kernel_rfl

theorem f_cnt : jcCnt.all (fun p ↦ isCnt p.1) = true := by qppm_kernel_rfl

theorem f_body : (bodyApps xJC_srcDefs).all notCnt = true := by qppm_kernel_rfl

theorem f_checks : jcRows.all rowChecks = true := by qppm_kernel_rfl

theorem f_params : jcRows.map (fun d ↦ (GadgetEnv.find jcInlinedGadgets d.g).map (·.params)) =
    jcRows.map (fun d ↦ some d.xs) := by
  rw [inlined_lit]
  qppm_kernel_rfl

theorem f_counts :
    jcRows.map (countsBy (compileKW false .plainOpen) countS countA) = jcRows.map countsExpected := by
  qppm_kernel_rfl

theorem f_zero : (quietRows jcRows).map (requestBy (compileKW false .plainOpen) jcArtifact.gadgets
    quietGadgets) = (quietRows jcRows).map (fun _ ↦ some (some .zero)) := by
  qppm_kernel_rfl

/-- ★★ **The Jacinto2026 library's facts**, against the inlined source. -/
theorem jc_facts : LibFactsBy (compileKW false .plainOpen) jcInlinedGadgets jcArtifact.gadgets
    xJC_srcDefs jcCnt countS countA quietGadgets jcRows :=
  ⟨f_tableL, f_tableT, quiet_lib, f_fresh, f_cnt, f_body, f_checks, f_params, f_counts, f_zero⟩

#verify_clean jc_transport
#verify_clean jc_defs
#verify_clean jc_names
#verify_clean jc_budgeted
#verify_clean jc_givenRows
#verify_clean jc_facts

end FormalRV.Audit.Jacinto2026.Compilation.GadgetRows
