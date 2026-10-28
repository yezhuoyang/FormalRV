import FormalRV.Audit.Gidney2025.Semantic.Compilation.GadgetRows.Defs
import FormalRV.Audit.Gidney2025.Semantic.Cleanup.HoareVent

/-!
# Kernel facts for instantiating the gadget rows at `ventCorrectAt`

This module proves the kernel facts for instantiating `gidney2025_gadget_rows` at `ventCorrectAt`
(`ventName`, with formals `ventXs`). `src_defs_paper` shows that the source `define` table is the paper
proof's `gDefs`, and `vent_found` and `vent_outcomes` show that the gadget's row in the list is the
paper's parsed source row `gVentReq` at its formals, with no synthesis budget and no `outcomes`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.Audit.Gidney2025.Compilation.GadgetRows

open FormalRV.QParamSpec.QParamSpec FormalRV.Descent.Passes.SpecText FormalRV.Descent.Passes.LibRows

def ventName : String := "ventCorrectAt"

def ventXs : List String := ["mBase", "stride", "width", "tgtBase", "tgtStride"]

theorem src_defs_paper : xG25_srcDefs = FormalRV.Audit.Gidney2025.ResourceProof.gDefs := by
  qppm_kernel_rfl

theorem vent_found :
    (g25Rows.find? (·.g == ventName)).map
        (fun d ↦ (d.g, d.xs, d.E, d.src.assumes, d.src.ensures, d.src.outcomes, d.src.given)) =
      some (ventName, ventXs, none, FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.assumes,
        FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.ensures, .none,
        FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.given) := by
  qppm_kernel_rfl

theorem vent_outcomes : FormalRV.Audit.Gidney2025.SemanticProof.gVentReq.outcomes = .none := by
  qppm_kernel_rfl

end FormalRV.Audit.Gidney2025.Compilation.GadgetRows
