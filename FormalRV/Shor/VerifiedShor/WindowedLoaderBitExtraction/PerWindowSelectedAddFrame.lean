import FormalRV.Shor.VerifiedShor.WindowedLoaderBitExtraction.StateBuilderReconstruction

/-!
# Frame helper for the window-2 selected-add gate

This module proves `toyWindow2SelectedAddGate_commute_update_inactive`: the composed window-size-2
selected-add gate commutes with an update at any position above the SQIR/Cuccaro layout that is not
the window bits or the equality flag. It is the frame step used to run one window's gate on a
multi-window input.
-/

namespace FormalRV.Shor.VerifiedShor
namespace Windowed
open FormalRV.SQIRPort
open FormalRV.Arithmetic
open FormalRV.Framework (Gate)
open FormalRV.Framework (Gate update)

/-! ## Phase R7d^xxiv — per-window selected-add frame helper

The frame helper for the toy windowSize=2 selected-add gate. Says that
the gate commutes with an `update _ p v` whenever `p` is "inactive":
above the Cuccaro workspace, distinct from the gate's active window
positions, and distinct from `flagIdx`.

This is the key bridge for proving the full multi-window correctness
theorem `toyWindow2SelectedAddGate_on_windowed2Input` (see the docstring
of that theorem stub below for the proof strategy). -/

/-- **Frame helper for the selected-add gate.**

`toyWindow2SelectedAddGate` at active window positions `(b0Idx, b1Idx,
flagIdx)` commutes with any `update _ p v` where `p` is disjoint from
the gate's support. Specifically:
- `p` is above the Cuccaro workspace (`p ≥ 2 + 2*bits + 1`),
- `p` is not the active b0 / b1 positions,
- `p` is not `flagIdx`.

The proof composes primitive frame lemmas (`Gate.applyNat_X_commute
_update_outside_fun`, `applyNat_CCX_commute_update_disjoint`,
`style_controlledModAddConst_gate_commute_update_outside_fun`)
through `applyNat_seq_commute_update` per case gate (Case 1, 2, 3), then
chains the three case gates via two more `applyNat_seq_commute_update`. -/
theorem toyWindow2SelectedAddGate_commute_update_inactive
    (bits N a k flagIdx b0Idx b1Idx p : Nat) (v : Bool) (s : Nat → Bool)
    (hp_hi : 2 + 2 * bits + 1 ≤ p)
    (hp_ne_b0 : p ≠ b0Idx)
    (hp_ne_b1 : p ≠ b1Idx)
    (hp_ne_flag : p ≠ flagIdx) :
    Gate.applyNat (toyWindow2SelectedAddGate bits N a k flagIdx b0Idx b1Idx)
        (update s p v)
      = update
          (Gate.applyNat
            (toyWindow2SelectedAddGate bits N a k flagIdx b0Idx b1Idx) s)
          p v := by
  have hp_out : p < 2 ∨ 2 + (2 * bits + 1) ≤ p := Or.inr (by omega)
  have hp_ne_one : p ≠ 1 := by omega
  -- Primitive commute proofs (universally quantified over inner state).
  have hX_b0 : ∀ f', Gate.applyNat (Gate.X b0Idx) (update f' p v)
                    = update (Gate.applyNat (Gate.X b0Idx) f') p v :=
    fun f' => Gate.applyNat_X_commute_update_outside_fun b0Idx p v f' hp_ne_b0
  have hX_b1 : ∀ f', Gate.applyNat (Gate.X b1Idx) (update f' p v)
                    = update (Gate.applyNat (Gate.X b1Idx) f') p v :=
    fun f' => Gate.applyNat_X_commute_update_outside_fun b1Idx p v f' hp_ne_b1
  have hCCX : ∀ f', Gate.applyNat (Gate.CCX b0Idx b1Idx flagIdx)
                       (update f' p v)
                  = update (Gate.applyNat (Gate.CCX b0Idx b1Idx flagIdx) f') p v :=
    fun f' => applyNat_CCX_commute_update_disjoint b0Idx b1Idx flagIdx f' p v
                hp_ne_b0 hp_ne_b1 hp_ne_flag
  have hM1 : ∀ f', Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 1) flagIdx 1) (update f' p v)
                  = update (Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 1) flagIdx 1) f') p v :=
    fun f' => style_controlledModAddConst_gate_commute_update_outside_fun
                bits N (tableValue a N 2 k 1) flagIdx p v f'
                hp_out hp_ne_one hp_ne_flag
  have hM2 : ∀ f', Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 2) flagIdx 1) (update f' p v)
                  = update (Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 2) flagIdx 1) f') p v :=
    fun f' => style_controlledModAddConst_gate_commute_update_outside_fun
                bits N (tableValue a N 2 k 2) flagIdx p v f'
                hp_out hp_ne_one hp_ne_flag
  have hM3 : ∀ f', Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 3) flagIdx 1) (update f' p v)
                  = update (Gate.applyNat
                     (sqir_style_controlledModAddConst_gate bits 2 N
                       (tableValue a N 2 k 3) flagIdx 1) f') p v :=
    fun f' => style_controlledModAddConst_gate_commute_update_outside_fun
                bits N (tableValue a N 2 k 3) flagIdx p v f'
                hp_out hp_ne_one hp_ne_flag
  -- Case-1 gate commute (5-layer seq X-CCX-M-CCX-X).
  have hCase1 : ∀ f', Gate.applyNat
                        (toyWindow2Case1Gate bits N a k flagIdx b0Idx b1Idx)
                        (update f' p v)
                    = update (Gate.applyNat
                        (toyWindow2Case1Gate bits N a k flagIdx b0Idx b1Idx) f')
                        p v := by
    intro f'
    show Gate.applyNat (Gate.seq (Gate.X b1Idx)
            (Gate.seq (Gate.CCX b0Idx b1Idx flagIdx)
              (Gate.seq
                (sqir_style_controlledModAddConst_gate bits 2 N
                  (tableValue a N 2 k 1) flagIdx 1)
                (Gate.seq (Gate.CCX b0Idx b1Idx flagIdx) (Gate.X b1Idx)))))
          (update f' p v) = _
    exact applyNat_seq_commute_update _ _ f' p v hX_b1
            (fun f'' => applyNat_seq_commute_update _ _ f'' p v hCCX
              (fun f''' => applyNat_seq_commute_update _ _ f''' p v hM1
                (fun f'''' => applyNat_seq_commute_update _ _ f'''' p v hCCX hX_b1)))
  -- Case-2 gate commute (5-layer seq X-CCX-M-CCX-X).
  have hCase2 : ∀ f', Gate.applyNat
                        (toyWindow2Case2Gate bits N a k flagIdx b0Idx b1Idx)
                        (update f' p v)
                    = update (Gate.applyNat
                        (toyWindow2Case2Gate bits N a k flagIdx b0Idx b1Idx) f')
                        p v := by
    intro f'
    show Gate.applyNat (Gate.seq (Gate.X b0Idx)
            (Gate.seq (Gate.CCX b0Idx b1Idx flagIdx)
              (Gate.seq
                (sqir_style_controlledModAddConst_gate bits 2 N
                  (tableValue a N 2 k 2) flagIdx 1)
                (Gate.seq (Gate.CCX b0Idx b1Idx flagIdx) (Gate.X b0Idx)))))
          (update f' p v) = _
    exact applyNat_seq_commute_update _ _ f' p v hX_b0
            (fun f'' => applyNat_seq_commute_update _ _ f'' p v hCCX
              (fun f''' => applyNat_seq_commute_update _ _ f''' p v hM2
                (fun f'''' => applyNat_seq_commute_update _ _ f'''' p v hCCX hX_b0)))
  -- Case-3 gate commute (3-layer seq CCX-M-CCX).
  have hCase3 : ∀ f', Gate.applyNat
                        (toyWindow2Case3Gate bits N a k flagIdx b0Idx b1Idx)
                        (update f' p v)
                    = update (Gate.applyNat
                        (toyWindow2Case3Gate bits N a k flagIdx b0Idx b1Idx) f')
                        p v := by
    intro f'
    show Gate.applyNat (Gate.seq (Gate.CCX b0Idx b1Idx flagIdx)
            (Gate.seq
              (sqir_style_controlledModAddConst_gate bits 2 N
                (tableValue a N 2 k 3) flagIdx 1)
              (Gate.CCX b0Idx b1Idx flagIdx))) (update f' p v) = _
    exact applyNat_seq_commute_update _ _ f' p v hCCX
            (fun f'' => applyNat_seq_commute_update _ _ f'' p v hM3 hCCX)
  -- Compose: toyWindow2SelectedAddGate = Case1Gate ; Case2Gate ; Case3Gate.
  show Gate.applyNat (Gate.seq (toyWindow2Case1Gate bits N a k flagIdx b0Idx b1Idx)
          (Gate.seq (toyWindow2Case2Gate bits N a k flagIdx b0Idx b1Idx)
                    (toyWindow2Case3Gate bits N a k flagIdx b0Idx b1Idx)))
        (update s p v) = _
  exact applyNat_seq_commute_update _ _ s p v hCase1
          (fun f'' => applyNat_seq_commute_update _ _ f'' p v hCase2 hCase3)

end Windowed
end FormalRV.Shor.VerifiedShor
