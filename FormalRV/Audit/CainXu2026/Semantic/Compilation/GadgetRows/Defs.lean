import FormalRV.Descent.Passes.LibRows
import FormalRV.Audit.CainXu2026.Semantic.Compilation.GadgetRows.Rows
import FormalRV.Audit.CainXu2026.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# CainXu2026 library rows and parameters

This module fixes the parameters of the library row theorem for the CainXu2026 library: the artifact's
gadget rows `cxRows`, the count functions `cxCnt`, the count names `countS` and `countA`, the gadgets that
request no synthesis (`quietGadgets`), the record-conditioned rows (`cxGivenNames`) and the gadgets with no
source spec (`cxBare`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

/-- **The artifact's gadget rows.** -/
abbrev cxRows : List GRow := gadgetRows xCX_formals xCX_source xCX_plan xCX_artifact

/-- The count functions of the row table. -/
abbrev cxCnt : DefEnv := xCX_defs.drop xCX_srcDefs.length

def countS : List String := ["dim"]
def countA : List String := ["T", "Tbar"]

/-- The library outside the readout requests no synthesis. -/
def quietGadgets : List String :=
  (cxArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "cxIQFTRead" && n != "cxIQFT")

/-- The record-conditioned rows (`given`). -/
def cxGivenNames : List String := []

/-- The gadgets with no source spec (`ensures unspecified within …`): no row in the list. -/
def cxBare : List String := []

end FormalRV.Audit.CainXu2026.Compilation.GadgetRows
