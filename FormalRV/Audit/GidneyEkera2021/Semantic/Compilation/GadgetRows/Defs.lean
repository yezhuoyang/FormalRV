import FormalRV.Descent.Passes.LibRows
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Rows
import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# GE2021 library rows and parameters

This module fixes the parameters of the library row theorem for the GE2021 library: the artifact's gadget
rows `geRows`, the count functions `geCnt`, the count names `countS` and `countA`, the gadgets that request
no synthesis (`quietGadgets`), the record-conditioned rows (`geGivenNames`) and the gadgets with no source
spec (`geBare`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

/-- **The artifact's gadget rows.** -/
abbrev geRows : List GRow := gadgetRows xGE_formals xGE_source xGE_plan xGE_artifact

/-- The count functions of the row table. -/
abbrev geCnt : DefEnv := xGE_defs.drop xGE_srcDefs.length

def countS : List String := ["dim"]
def countA : List String := ["T", "Tbar"]

/-- The library outside the readout requests no synthesis. -/
def quietGadgets : List String :=
  (geArtifact.gadgets.map (·.name)).filter (fun n ↦ n != "gIdealIQFT" && n != "gIdealIQFTRead")

/-- The record-conditioned rows (`given`). -/
def geGivenNames : List String := []

/-- The gadgets with no source spec (`ensures unspecified within …`): no row in the list. -/
def geBare : List String := []

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
