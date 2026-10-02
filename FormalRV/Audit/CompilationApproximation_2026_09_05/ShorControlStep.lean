import FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlMCPQuantum

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlStep
open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpecPPM.SourceExecution
open FormalRV.QParamSpec.BasisRail (gateCom gate_wellTyped_mono)
open FormalRV.QParamSpec.CorpusShor
open FormalRV.QParamSpec.CorpusShorRow.WireA (ctrlGateCom control?_gateCom_gateShift)
open FormalRV.QParamSpec.CorpusShorRow.SlEmbed (gateShift_add)
open FormalRV.QParamSpec.CorpusShorRow.WorkBand
open FormalRV.QParamSpec.CorpusShorRow.ControlLift
open FormalRV.Resource (width)
open ShorControlMCPQuantum (sourceGate adapter multiply)
open ShorControlCopy (copy)
open Matrix

def Clean (off bits : Nat) (f : Nat → Bool) : Prop :=
  f (off + (4 * bits + 3)) = false ∧ f (off + (4 * bits + 4)) = false ∧
    f (off + (4 * bits + 5)) = false ∧ f (off + (4 * bits + 6)) = false

noncomputable def copied (dim control off bits : Nat) (body : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (gateCom dim (.CX control (off + (4 * bits + 5)))) body)
    (gateCom dim (.CX control (off + (4 * bits + 5))))

theorem source_shift (bits N a ainv off : Nat) :
    sourceGate bits N a ainv off = gateShift off (modmult_MCP_gate bits N a ainv) := by
  rw [modmult_MCP_gate, modmult_inplace_shifted, ← gateShift_eq_shift bits]
  change Gate.seq (gateShift off (encode_to_mult_adapter bits))
    (.seq (gateShift (off + bits) (modmult_inplace_candidate bits N a ainv))
      (gateShift off (encode_to_mult_adapter bits))) =
    Gate.seq (gateShift off (encode_to_mult_adapter bits))
      (.seq (gateShift off (gateShift bits (modmult_inplace_candidate bits N a ainv)))
        (gateShift off (encode_to_mult_adapter bits)))
  rw [gateShift_add]

theorem source_wellTyped (bits N a ainv off : Nat) (hb : 1 ≤ bits) :
    Gate.WellTyped (off + (4 * bits + 3)) (sourceGate bits N a ainv off) :=
  ⟨ShorControlMCPQuantum.adapter_wellTyped bits off hb,
    ShorControlMCPQuantum.multiply_wellTyped bits N a ainv off hb,
    ShorControlMCPQuantum.adapter_wellTyped bits off hb⟩

theorem copied_quantum (dim bits N a ainv off control : Nat)
    (hb : 1 ≤ bits) (hc : control < off) (hfit : off + (4 * bits + 6) < dim) :
    ∃ actual : BaseCom dim,
      At FormalRV.Audit.Vanilla.CtrlDescend.shGadgetsCtl 64 [] dim
        (ShorControlMCPQuantum.parameters bits N a ainv) off
        ShorControlMCPParsed.transformed.body actual ∧
      ∀ f f' : Nat → Bool, Clean off bits f → Clean off bits f' →
        c_eval (copied dim control off bits actual) (f_to_vec dim f * (f_to_vec dim f')ᴴ) =
          c_eval (ctrlGateCom dim control (sourceGate bits N a ainv off))
            (f_to_vec dim f * (f_to_vec dim f')ᴴ) := by
  obtain ⟨S, T, Cslot, hs, ht, hslot, hq⟩ :=
    ShorControlMCPQuantum.controlled_body dim bits N a ainv off hb hfit
  have hS : S = gateCom dim (sourceGate bits N a ainv off) :=
    Option.some.inj ((hs []).symm.trans
      (ShorControlMCPQuantum.source_execution dim bits N a ainv off []))
  subst S
  have hg0 := source_wellTyped bits N a ainv off hb
  have wg := ShorControlMCP.width_of_wellTyped _ _ hg0
  have hg : Gate.WellTyped dim (sourceGate bits N a ainv off) :=
    gate_wellTyped_mono hg0 (by omega)
  have outer : Com.control? control (gateCom dim (sourceGate bits N a ainv off)) =
      some (ctrlGateCom dim control (sourceGate bits N a ainv off)) := by
    rw [source_shift]
    exact control?_gateCom_gateShift dim off control hc _
  refine ⟨T, ht, ?_⟩
  intro f f' hf hf'
  have copies : OuterRelabel dim (gateCom dim (.CX control (off + (4 * bits + 5))))
      (copy control (off + (4 * bits + 5))) := by
    rw [ShorControlCopy.copy_eq_cx]
    exact outerRelabel_gateCom _ ⟨by omega, by omega, by omega⟩
  have inner := hq (copy control (off + (4 * bits + 5)) f)
    (copy control (off + (4 * bits + 5)) f')
  have iz : off + (bits + (3 * bits + 3)) = off + (4 * bits + 3) := by omega
  have is : off + (bits + (3 * bits + 4)) = off + (4 * bits + 4) := by omega
  have hn3 : off + (4 * bits + 3) ≠ off + (4 * bits + 5) := by omega
  have hn4 : off + (4 * bits + 4) ≠ off + (4 * bits + 5) := by omega
  have hn6 : off + (4 * bits + 6) ≠ off + (4 * bits + 5) := by omega
  simp only [iz, is] at inner
  have innerEq := inner
    (by simpa [copy, hn3] using hf.1) (by simpa [copy, hn3] using hf'.1)
    (by simpa [copy, hn4] using hf.2.1) (by simpa [copy, hn4] using hf'.2.1)
    (by simpa [copy, hn6] using hf.2.2.2) (by simpa [copy, hn6] using hf'.2.2.2)
  have result := ShorControlCopy.copy_control_uncopy_quantum
    (dim := dim) (control := control) (slot := off + (4 * bits + 5))
    (gateCom dim (sourceGate bits N a ainv off))
    (ctrlGateCom dim control (sourceGate bits N a ainv off)) Cslot
    (Gate.applyNat (sourceGate bits N a ainv off)) (by omega) (by omega) (by omega)
    outer hslot (leafWT_gateCom _ hg) (relabels_gateCom _ hg)
    (ShorControlCopy.gate_fresh_of_within 0 (off + (4 * bits + 3))
      (off + (4 * bits + 5)) _ (ShorControlMCP.within_bound _ _ wg) (Or.inr (by omega)))
    f f' hf.2.2.1 hf'.2.2.1
  simp only [copied, c_eval_useq]
  rw [copies, innerEq]
  rw [c_eval_useq, copies, c_eval_useq] at result
  exact result

#verify_clean source_shift
#verify_clean source_wellTyped
#verify_clean copied_quantum
end FormalRV.Audit.CompilationApproximation_2026_09_05.ShorControlStep
