import FormalRV.Descent.Passes.LibRows
import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Rows
import FormalRV.Audit.Gidney2025.Semantic.Compilation.ArtifactIsTheCompilation

/-!
# Gidney2025 library rows and parameters

This module fixes the parameters of the library row theorem for the Gidney2025 library: the artifact's
gadget rows `g25Rows`, the count functions `g25Cnt`, the count names `countS` and `countA`, the gadgets that
request no synthesis (`quietGadgets`), the record-conditioned rows (`g25GivenNames`) and the gadgets with no
source spec (`g25Bare`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

/-- **The artifact's gadget rows.** -/
abbrev g25Rows : List GRow := gadgetRows xG25_formals xG25_source xG25_plan xG25_artifact

/-- The count functions of the row table. -/
abbrev g25Cnt : DefEnv := xG25_defs.drop xG25_srcDefs.length

def countS : List String := ["dim"]
def countA : List String := ["Tanf", "Tbar", "Pmod", "Pm1"]

/-- The library outside the readout requests no synthesis. -/
def quietGadgets : List String :=
  (g25Artifact.gadgets.map (·.name)).filter (fun n ↦ n != "gGradientPrep")

/-- The record-conditioned rows (`given`). -/
def g25GivenNames : List String := ["gQftStage", "gQftMeasure", "gLoop3Step", "gLoop3", "mxDescending", "gidneyModAddBackRec"]

/-- The gadgets with no source spec (`ensures unspecified within …`): no row in the list. -/
def g25Bare : List String := ["gidneyAddMeasured", "addConstMeasured"]

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
