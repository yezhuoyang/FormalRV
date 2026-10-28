import FormalRV.Arithmetic.ModMult.ModMultDef
import FormalRV.Arithmetic.ModMult.Internal.AccumulatorRange

/-!
# Semantic correctness of the SQIR-faithful in-place modular multiplier

This module states the correctness theorem `modmult_correct` for the multiplier `modmult_MCP_gate`
defined in `ModMultDef`: for `a·ainv ≡ 1 mod N` and `2N ≤ 2^bits`, the compiled gate satisfies
`MultiplyCircuitProperty a N`, so on the SQIR-faithful encoding it maps the data register
`x ↦ (a · x) mod N` in place. The proof goes through the shared `Gate.applyNat` semantic core, via
`modmult_MCP_gate_apply_encode` from the internal accumulator-range layer.
-/

namespace FormalRV.Arithmetic

open FormalRV.Framework
open FormalRV.Framework.Gate

/-- **SQIR modular multiplier — semantic correctness (THE headline).**

For valid Shor parameters (`a·ainv ≡ 1 mod N`, `2N ≤ 2^bits`), the MCP-layout
gate `modmult_MCP_gate bits N a ainv` satisfies
`MultiplyCircuitProperty a N` — i.e. on the SQIR-faithful encoding it maps the
data register `x ↦ (a · x) mod N` in place. Proven through the `Gate.applyNat`
semantic core. -/
theorem modmult_correct (bits N a ainv : Nat)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (h_ainv_le : ainv ≤ N) (h_inv : (a * ainv) % N = 1) :
    FormalRV.SQIRPort.MultiplyCircuitProperty a N bits (sqir_modmult_rev_anc bits)
      (Gate.toUCom (modmult_total_dim bits) (modmult_MCP_gate bits N a ainv)) := by
  unfold modmult_total_dim
  apply toUCom_satisfies_MultiplyCircuitProperty_of_applyNat_encodeDataZeroAnc
    (modmult_MCP_gate_wellTyped bits N a ainv hbits hN_pos hN hN2)
    hN
  intro x hx
  exact modmult_MCP_gate_apply_encode bits N a ainv x hbits hN_pos hN hN2 h_ainv_le hx h_inv

end FormalRV.Arithmetic
