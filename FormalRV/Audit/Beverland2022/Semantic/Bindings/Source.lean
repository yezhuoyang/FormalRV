import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Bindings

/-!
# Parsed source of the Beverland algorithm translation

These declarations bind the authored, parametric recycled-window translation. They do not bind
the unavailable Rust/QIR trace behind Appendix F. The imported arithmetic bodies are reused
verbatim; the new integration and adaptive readout still require a composition proof.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Shor.Program.GateLang
open FormalRV.QParam

prog_env bvGadgets from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
prog_def bvProgram from "FormalRV/Audit/Beverland2022/Beverland2022.prog"
qparmspec_defs bvDefs from "FormalRV/Audit/Beverland2022/Beverland2022.prog"

/-- Each body named by the reuse equalities below is present in the parsed source. -/
theorem beverland_reused_gadgets_present :
    ["gMultiplicationRwLoaded", "relocAdder", "cosetPrepFromZero"].all
      (fun name => (bvGadgets.find? (fun d => d.name == name)).isSome) = true := rfl

/-- Imported arithmetic is the existing GE2021 arithmetic, with no copied implementation. -/
theorem beverland_reused_multiplication :
    bvGadgets.find? (fun d => d.name == "gMultiplicationRwLoaded") =
      GidneyEkera2021.ResourceProof.geGadgets.find?
        (fun d => d.name == "gMultiplicationRwLoaded") := rfl

/-- The adder used by the single-piece specialization is the existing parsed adder. -/
theorem beverland_reused_adder :
    bvGadgets.find? (fun d => d.name == "relocAdder") =
      GidneyEkera2021.ResourceProof.geGadgets.find? (fun d => d.name == "relocAdder") := rfl

/-- Coset preparation uses the existing parsed implementation. -/
theorem beverland_reused_coset_preparation :
    bvGadgets.find? (fun d => d.name == "cosetPrepFromZero") =
      GidneyEkera2021.ResourceProof.geGadgets.find?
        (fun d => d.name == "cosetPrepFromZero") := rfl

end FormalRV.Audit.Beverland2022.Semantic
