import FormalRV.Arithmetic.ModMult
import FormalRV.Shor.VerifiedShor.ModMul.MultiplierStepLayout

/-!
# MCP adapter layout and the SQIR/Cuccaro MCP bridge through interfaces

This module defines `MCPAdapterLayout`, the level-3 layout that maps the MCP encoding to the shifted
multiplier layout, and its SQIR/Cuccaro instance `sqirCuccaroLayout`. The MCP encoding, shift and
adapter facts are the `FormalRV.Arithmetic` lemmas about the instance's fields
(`encodeDataZeroAnc_data`, `Gate.applyNat_shift_at_lo`, `encode_to_mult_adapter_correct`,
`encode_to_mult_adapter_reverse`), and the MCP gate's facts are `ModMul.gateMCP_apply_encode`,
`ModMul.gateMCP_wellTyped` and `ModMul.satisfiesMultiplyCircuitProperty`. This module states them
through the layout's fields: the in-place candidate state equality, the MCP gate's action on encoded
inputs and its well-typedness, and that it satisfies `MultiplyCircuitProperty`
(`sqirCuccaro_inplace_candidate_state_eq_via_interface`,
`sqirCuccaro_gateMCP_apply_encode_via_interfaces`,
`sqirCuccaro_gateMCP_wellTyped_via_interfaces`,
`sqirCuccaro_satisfiesMultiplyCircuitProperty_via_interfaces`).
-/

namespace FormalRV.Shor.VerifiedShor
namespace MCPAdapter
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate update)

/-! ### Level-3 layout structure

`MCPAdapterLayout` packages the adapter between the internal
multiplier register layout and the Shor-MCP-facing encoding
(`encodeDataZeroAnc`).  Data-level only; the semantic theorems are
stated below through the SQIR/Cuccaro instance's fields. -/
structure MCPAdapterLayout where
  /-- The underlying Level-2 multiplier-step layout. -/
  step                   : MultiplierStep.MultiplierStepLayout
  /-- Outer total dimension: `bits + ancilla`. -/
  totalDim               : Nat → Nat
  /-- Shor-MCP-facing input encoder: `|x⟩|0_anc⟩` packed
  big-endian. -/
  mcpEncode              : (bits anc x : Nat) → Nat → Bool
  /-- Shifted internal multiplier input encoder (positions
  `[0, bits)` reserved for the outer data register). -/
  shiftedMultInputEncode : (bits m acc : Nat) → Nat → Bool
  /-- Shift offset (the amount by which to shift the internal
  multiplier gate up — currently `bits`). -/
  shiftOffset            : Nat → Nat
  /-- Gate-level shift operator. -/
  shiftGate              : Nat → Gate → Gate
  /-- Adapter gate that maps the MCP encoding to the shifted
  internal layout (a register-reversal swap). -/
  encodeAdapter          : Nat → Gate

/-! ### SQIR/Cuccaro MCP adapter layout instance -/
def sqirCuccaroLayout : MCPAdapterLayout where
  step                   := MultiplierStep.sqirCuccaroLayout
  totalDim               := modmult_total_dim
  mcpEncode              := encodeDataZeroAnc
  shiftedMultInputEncode := mult_input_F_shifted
  shiftOffset            := fun bits => bits
  shiftGate              := Gate.shift
  encodeAdapter          := encode_to_mult_adapter

/-! ### Smoke theorems -/

theorem sqirCuccaro_totalDim_eq (bits : Nat) :
    sqirCuccaroLayout.totalDim bits = modmult_total_dim bits := rfl

theorem sqirCuccaro_mcpEncode_eq (bits anc x : Nat) :
    sqirCuccaroLayout.mcpEncode bits anc x = encodeDataZeroAnc bits anc x := rfl

/-! ### MCP bridge via interface (Phase R6h — fallback wrappers)

These theorems lift the constant-multiplier theorem (R6g) and the
in-place wrapper to the MCP-encoding `MultiplyCircuitProperty`
bridge.  Like R6f/R6g, these are **fallback wrappers**: statement
uses MCP-adapter layout fields, proof routes through the existing
SQIR theorems. -/

theorem sqirCuccaro_inplace_candidate_state_eq_via_interface
    (bits N a ainv x : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (h_ainv_le : ainv ≤ N) (hx : x < N) (h_inv : (a * ainv) % N = 1) :
    Gate.applyNat (modmult_inplace_candidate bits N a ainv)
        (MultiplierStep.sqirCuccaroLayout.multInputEncode bits x 0)
      = MultiplierStep.sqirCuccaroLayout.multInputEncode bits ((a * x) % N) 0 :=
  modmult_inplace_candidate_state_eq bits N a ainv x hbits hN_pos hN hN2 h_ainv_le hx h_inv

theorem sqirCuccaro_gateMCP_apply_encode_via_interfaces
    (bits N a ainv x : Nat) (hbits : 1 ≤ bits)
    (hN_pos : 0 < N) (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (h_ainv_le : ainv ≤ N) (hx : x < N) (h_inv : (a * ainv) % N = 1) :
    Gate.applyNat (ModMul.gateMCP bits N a ainv)
        (sqirCuccaroLayout.mcpEncode bits (ModMul.ancillaWidth bits) x)
      = sqirCuccaroLayout.mcpEncode bits (ModMul.ancillaWidth bits) ((a * x) % N) :=
  ModMul.gateMCP_apply_encode bits N a ainv x hbits hN_pos hN hN2 h_ainv_le hx h_inv

theorem sqirCuccaro_gateMCP_wellTyped_via_interfaces
    (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits) :
    Gate.WellTyped (sqirCuccaroLayout.totalDim bits)
      (ModMul.gateMCP bits N a ainv) :=
  ModMul.gateMCP_wellTyped bits N a ainv hbits hN_pos hN hN2

theorem sqirCuccaro_satisfiesMultiplyCircuitProperty_via_interfaces
    (bits N a ainv : Nat) (hbits : 1 ≤ bits) (hN_pos : 0 < N)
    (hN : N ≤ 2^bits) (hN2 : 2 * N ≤ 2^bits)
    (h_ainv_le : ainv ≤ N) (h_inv : (a * ainv) % N = 1) :
    FormalRV.SQIRPort.MultiplyCircuitProperty a N bits
      (ModMul.ancillaWidth bits)
      (Gate.toUCom (sqirCuccaroLayout.totalDim bits)
        (ModMul.gateMCP bits N a ainv)) :=
  ModMul.satisfiesMultiplyCircuitProperty bits N a ainv hbits hN_pos hN hN2 h_ainv_le h_inv

end MCPAdapter
end FormalRV.Shor.VerifiedShor
