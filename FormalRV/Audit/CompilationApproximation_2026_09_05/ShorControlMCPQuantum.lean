import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPParsed
import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlIdentification

/-! Quantum correctness of the actual parsed MCP controlled twin at its real slot layout.
Canonical execution supplies both commands; existing arithmetic typing proves all wire bounds.
The clean borrowed wires are explicit. This is a callee theorem, not whole-program Shor. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPQuantum
open FormalRV.Framework FormalRV.BQAlgo FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.BasisRail (gateCom)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed (gateShift_add)
open FormalRV.Audit.Vanilla.CtrlDescend

def parameters (bits N a ainv : Nat) : VarEnv :=
  ShorControlIdentification.parameters bits N a ainv (4 * bits + 5) (4 * bits + 6)
def adapter (bits off : Nat) : Gate := gateShift off (encode_to_mult_adapter bits)
def multiply (bits N a ainv off : Nat) : Gate :=
  gateShift (off + bits) (modmult_inplace_candidate bits N a ainv)
def sourceGate (bits N a ainv off : Nat) : Gate :=
  .seq (adapter bits off) (.seq (multiply bits N a ainv off) (adapter bits off))
def targetGate (bits N a ainv off : Nat) : Gate :=
  ShorControlMCP.implemented (off + (4 * bits + 5)) (off + (4 * bits + 6))
    (off + (bits + (3 * bits + 3))) (off + (bits + (3 * bits + 4)))
    (adapter bits off) (multiply bits N a ainv off)

theorem source_execution (dim bits N a ainv off : Nat) :
    At shGadgetsV 64 [] dim (parameters bits N a ainv) off ShorControlMCPParsed.original.body
      (gateCom dim (sourceGate bits N a ainv off)) := by
  have h := ShorControlMCPParsed.source_execution dim off
    (ShorControlIdentification.parameters bits N a ainv (4 * bits + 5) (4 * bits + 6))
  simp only [ShorControlMCPParsed.source_gate, ShorControlMCPParsed.adapterGate,
    ShorControlMCPParsed.multiplyGate, ShorControlIdentification.adapter_gate,
    ShorControlIdentification.inPlace_gate] at h
  change At shGadgetsV 64 [] dim (parameters bits N a ainv) off
    ShorControlMCPParsed.original.body
    (gateCom dim (.seq (gateShift off (encode_to_mult_adapter bits))
      (.seq (gateShift off (gateShift bits (modmult_inplace_candidate bits N a ainv)))
        (gateShift off (encode_to_mult_adapter bits))))) at h
  rw [gateShift_add] at h
  exact h

theorem target_execution (dim bits N a ainv off : Nat) :
    At shGadgetsCtl 64 [] dim (parameters bits N a ainv) off ShorControlMCPParsed.transformed.body
      (gateCom dim (targetGate bits N a ainv off)) := by
  have h := ShorControlMCPParsed.target_execution dim off
    (ShorControlIdentification.parameters bits N a ainv (4 * bits + 5) (4 * bits + 6))
  rw [ShorControlMCPParsed.target_gate] at h
  -- Distribution through this small sequence never unfolds the parsed arithmetic bodies.
  have shift (control outerScratch slot innerScratch : Nat) (A B : Gate) :
      gateShift off (ShorControlMCP.implemented control outerScratch slot innerScratch A B) =
        ShorControlMCP.implemented (off + control) (off + outerScratch) (off + slot)
          (off + innerScratch) (gateShift off A) (gateShift off B) := by
    simp only [ShorControlMCP.implemented, ShorControlMCP.wrapped, gateShift,
      ShorControlMCPParsed.shift_control]
  rw [shift] at h
  simp only [ShorControlMCPParsed.adapterGate, ShorControlMCPParsed.multiplyGate,
    ShorControlIdentification.adapter_gate, ShorControlIdentification.inPlace_gate] at h
  change At shGadgetsCtl 64 [] dim (parameters bits N a ainv) off
    ShorControlMCPParsed.transformed.body
    (gateCom dim (ShorControlMCP.implemented (off + (4 * bits + 5)) (off + (4 * bits + 6))
      (off + (bits + (3 * bits + 3))) (off + (bits + (3 * bits + 4)))
      (gateShift off (encode_to_mult_adapter bits))
      (gateShift off (gateShift bits (modmult_inplace_candidate bits N a ainv))))) at h
  rw [gateShift_add] at h
  exact h

#verify_clean source_execution
#verify_clean target_execution
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPQuantum

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPQuantum
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.BasisRail (gateCom gate_wellTyped_mono)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow.WireA (ctrlGateCom)
open FormalRV.Audit.Vanilla.CtrlDescend
open FormalRV.Resource (width)
open Matrix

theorem adapter_wellTyped (bits off : Nat) (hb : 1 ≤ bits) :
    Gate.WellTyped (off + (4 * bits + 3)) (adapter bits off) :=
  ShorControlMCP.shifted_wellTyped off _ _
    (encode_to_mult_adapter_wellTyped_tight bits (4 * bits + 3) hb (Nat.le_refl _))

theorem multiply_wellTyped (bits N a ainv off : Nat) (hb : 1 ≤ bits) :
    Gate.WellTyped (off + (4 * bits + 3)) (multiply bits N a ainv off) := by
  have h := ShorControlMCP.shifted_wellTyped (off + bits) _ _
    (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3 * bits + 3) hb (Nat.le_refl _))
  rw [show off + bits + (3 * bits + 3) = off + (4 * bits + 3) by omega] at h
  exact h

/-- The actual parsed MCP twin implements coherent control of the original parsed body.
The witnesses come from canonical execution, and control compilation is proved to succeed. -/
theorem controlled_body (dim bits N a ainv off : Nat) (hb : 1 ≤ bits)
    (hfit : off + (4 * bits + 6) < dim) :
    ∃ source actual controller : BaseCom dim,
      At shGadgetsV 64 [] dim (parameters bits N a ainv) off
        ShorControlMCPParsed.original.body source ∧
      At shGadgetsCtl 64 [] dim (parameters bits N a ainv) off
        ShorControlMCPParsed.transformed.body actual ∧
      Com.control? (off + (4 * bits + 5)) source = some controller ∧
      ∀ f f' : Nat → Bool,
        f (off + (bits + (3 * bits + 3))) = false →
        f' (off + (bits + (3 * bits + 3))) = false →
        f (off + (bits + (3 * bits + 4))) = false →
        f' (off + (bits + (3 * bits + 4))) = false →
        f (off + (4 * bits + 6)) = false →
        f' (off + (4 * bits + 6)) = false →
        c_eval actual (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
          c_eval controller (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  have ha0 := adapter_wellTyped bits off hb
  have hm0 := multiply_wellTyped bits N a ainv off hb
  have wa0 := ShorControlMCP.width_of_wellTyped _ _ ha0
  have wm0 := ShorControlMCP.width_of_wellTyped _ _ hm0
  have ha : Gate.WellTyped dim (adapter bits off) := gate_wellTyped_mono ha0 (by omega)
  have hm : Gate.WellTyped dim (multiply bits N a ainv off) :=
    gate_wellTyped_mono hm0 (by omega)
  have wc : width (sourceGate bits N a ainv off) ≤ off + (4 * bits + 5) := by
    simp only [sourceGate, width, Nat.max_le]
    exact ⟨by omega, by omega, by omega⟩
  have compiled := ShorControlMCP.control_above dim (off + (4 * bits + 5))
    (sourceGate bits N a ainv off) wc
  refine ⟨gateCom dim (sourceGate bits N a ainv off), gateCom dim (targetGate bits N a ainv off),
    ctrlGateCom dim (off + (4 * bits + 5)) (sourceGate bits N a ainv off),
    source_execution dim bits N a ainv off, target_execution dim bits N a ainv off, compiled, ?_⟩
  intro f f' hz hz' hi hi' ho ho'
  exact ShorControlMCP.implemented_quantum dim (off + (4 * bits + 5)) (off + (4 * bits + 6))
    (off + (bits + (3 * bits + 3))) (off + (bits + (3 * bits + 4)))
    (adapter bits off) (multiply bits N a ainv off) _
    (by omega) (by omega) (by omega) hfit ha hm (by omega) (by omega)
    compiled f f' hz hz' hi hi' ho ho'

#verify_clean adapter_wellTyped
#verify_clean multiply_wellTyped
#verify_clean controlled_body
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPQuantum
