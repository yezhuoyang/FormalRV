import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Bindings

/-!
# Parsed source of the serial Pinnacle implementation

The source implements the paper's `ρ = 1` residue algorithm on a compact working register,
with explicit extra constraints that make its borrowed overflow and correction rails disjoint.
Its new orchestration carries measured lookup phases to the reverse loop or final input vent.

These equalities identify reused source bodies. They do not prove the new orchestration,
its compact placements, the opt-in map normalization, or a factoring success probability.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Pinnacle.Semantic

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

prog_env pnGadgets from "FormalRV/Audit/Pinnacle/Pinnacle.prog"
prog_def pnProgram from "FormalRV/Audit/Pinnacle/Pinnacle.prog"
qparmspec_defs pnDefs from "FormalRV/Audit/Pinnacle/Pinnacle.prog"

/-- Each body named by the reuse equalities below is present in the parsed source. -/
theorem pinnacle_reused_gadgets_present :
    ["gidneyAddNoCarry", "gidneyModAddBackRec", "powerProductRelease", "gQftMeasure"].all
      (fun name => (pnGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

/-- The measured adder is the existing parsed implementation. -/
theorem pinnacle_reused_adder :
    pnGadgets.find? (fun d => d.name == "gidneyAddNoCarry") =
      Gidney2025.ResourceProof.gGadgets.find? (fun d => d.name == "gidneyAddNoCarry") := rfl

/-- Modular wraparound correction reuses the existing measured conditional adder. -/
theorem pinnacle_reused_modular_fixup :
    pnGadgets.find? (fun d => d.name == "gidneyModAddBackRec") =
      Gidney2025.ResourceProof.gGadgets.find? (fun d => d.name == "gidneyModAddBackRec") := rfl

/-- The half-window phase products use the existing measured release body. -/
theorem pinnacle_reused_product_release :
    pnGadgets.find? (fun d => d.name == "powerProductRelease") =
      Gidney2025.ResourceProof.gGadgets.find? (fun d => d.name == "powerProductRelease") := rfl

/-- Semiclassical readout is imported without a second arithmetic implementation. -/
theorem pinnacle_reused_readout :
    pnGadgets.find? (fun d => d.name == "gQftMeasure") =
      Gidney2025.ResourceProof.gGadgets.find? (fun d => d.name == "gQftMeasure") := rfl

end FormalRV.Audit.Pinnacle.Semantic
