import FormalRV.Audit.GidneyEkera2021.Semantic.Compilation.GadgetRows.Defs
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookPhaseupSemantic
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.UnlookupSemantic

/-!
# Kernel facts for instantiating the gadget rows at the unlookup gadgets

This module proves the kernel facts for instantiating `ge2021_gadget_rows` at `ge2021UnlookPhaseup` and
`ge2021Unlookup`. `src_defs_paper` shows that the source `define` table the library theorem reads is the
paper proof's `newDefs`; `upp_found` and `unl_found` show that each gadget's row in the list is the
paper's parsed source row (`newUPP`, `newUNL`: assumes, ensures, outcomes and `given`) at its formals
(`uppXs`, `unlXs`), with no synthesis budget; and `unl_outcomes` states the unlookup's fair-record
`outcomes` clause.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows

open FormalRV.QParamSpec.QParamSpec FormalRV.Descent.Passes.SpecText FormalRV.Descent.Passes.LibRows

def uppName : String := "ge2021UnlookPhaseup"

def uppXs : List String :=
  ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH", "ppLow", "ppHigh", "tOff", "cb"]

theorem src_defs_paper : xGE_srcDefs = GEFullStatePilot.newDefs := by qppm_kernel_rfl

theorem upp_found :
    (geRows.find? (·.g == uppName)).map
        (fun d ↦ (d.g, d.xs, d.E, d.src.assumes, d.src.ensures, d.src.outcomes, d.src.given)) =
      some (uppName, uppXs, none, GEFullStatePilot.newUPP.assumes, GEFullStatePilot.newUPP.ensures,
        GEFullStatePilot.newUPP.outcomes, GEFullStatePilot.newUPP.given) := by
  qppm_kernel_rfl

def unlName : String := "ge2021Unlookup"

def unlXs : List String :=
  ["W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow", "ppHigh", "tOff",
    "cb"]

theorem unl_found :
    (geRows.find? (·.g == unlName)).map
        (fun d ↦ (d.g, d.xs, d.E, d.src.assumes, d.src.ensures, d.src.outcomes, d.src.given)) =
      some (unlName, unlXs, none, GEFullStatePilot.newUNL.assumes, GEFullStatePilot.newUNL.ensures,
        GEFullStatePilot.newUNL.outcomes, GEFullStatePilot.newUNL.given) := by
  qppm_kernel_rfl

theorem unl_outcomes : GEFullStatePilot.newUNL.outcomes =
    .prCmp (.one .c (.var "i")) (.lit 1) .eq (.div (.lit 1) (.lit 2)) := by qppm_kernel_rfl

end FormalRV.Audit.GidneyEkera2021.Compilation.GadgetRows
