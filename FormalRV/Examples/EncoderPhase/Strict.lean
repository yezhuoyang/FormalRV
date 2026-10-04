import FormalRV.Examples.EncoderPhase.Resources
import FormalRV.Compile.System.Physical.SystemEncoder

/-! Every gate and route in the actual preparation segment is recognized. The two allocations
precede this segment and the following syndrome circuit is outside it; their resource and
protocol obligations are certified on the complete listing by Resources. -/
namespace FormalRV.Examples.EncoderPhase.Strict

open FormalRV.Compile FormalRV.System.SysProg

def block : SystemEncoder.Block 0 := ⟨.anc, 0⟩
def env : String → Nat := fun _ ↦ 0
def segment (ops : List SysOp) := (ops.drop 2).take 4

theorem accepted :
    SystemEncoder.validate env block code (segment Baseline.ops) = true ∧
    SystemEncoder.validate env block code (segment SlowRoute.ops) = true ∧
    SystemEncoder.validate env block code (segment SlowDecode.ops) = true ∧
    SystemEncoder.validate env block code (segment SlowPrepare.ops) = true := by
  decide +kernel

theorem baseline : SystemEncoder.Certified env block code (segment Baseline.ops) :=
  SystemEncoder.validate_sound env block code _ accepted.1

theorem slowRoute : SystemEncoder.Certified env block code (segment SlowRoute.ops) :=
  SystemEncoder.validate_sound env block code _ accepted.2.1

theorem slowDecode : SystemEncoder.Certified env block code (segment SlowDecode.ops) :=
  SystemEncoder.validate_sound env block code _ accepted.2.2.1

theorem slowPrepare : SystemEncoder.Certified env block code (segment SlowPrepare.ops) :=
  SystemEncoder.validate_sound env block code _ accepted.2.2.2

def h : SysOp := {
  kind := .gate1q 0
  qubits := [⟨.anc, .lit 0, none, none⟩]
  startAt := ⟨.lit 0, .ns⟩ }

def cx : SysOp := { h with kind := .gate2q 0, qubits := [⟨.anc, .lit 0, some (.lit 1), none⟩] }

def refused : List SysOp := [
  { h with kind := .gate1q 99 },
  { h with kind := .gate1q 3 },
  { h with adaptive := true },
  { h with work := h.qubits },
  { h with consumes := h.qubits },
  { h with reads := [⟨.lit 0, .lit 0, .syndrome⟩] },
  { h with writes := [⟨.lit 0, .lit 0, .syndrome⟩] },
  { h with qubits := [⟨.data, .lit 0, none, none⟩] },
  { h with qubits := [⟨.anc, .lit 2, none, none⟩] },
  { h with qubits := [⟨.anc, .lit 0, none, some 0⟩] },
  { h with qubits := [] },
  { h with qubits := cx.qubits },
  { cx with qubits := h.qubits ++ h.qubits },
  { cx with qubits := [⟨.anc, .lit 0, none, none⟩, ⟨.anc, .lit 1, none, some 2⟩] },
  { cx with kind := .gate2q 1 },
  { h with kind := .route, qubits := [] },
  { h with kind := .route, qubits := h.qubits ++ h.qubits },
  { h with
    kind := .route
    qubits := h.qubits ++ [⟨.anc, .lit 2, some (.lit 1), none⟩] },
  { h with kind := .measure 1 },
  { h with kind := .requestAncilla (.lit 1) },
  { h with kind := .releaseAncilla (.lit 1) },
  { h with kind := .decodeSyndrome (.lit 1) }]

theorem malformed_rejected :
    refused.length = 22 ∧ refused.all (fun op ↦ (SystemEncoder.tokenOf env block op).isNone) := by
  decide +kernel

theorem cannot_hide_operation : refused.all (fun op ↦
    !(SystemEncoder.validate env block code (segment Baseline.ops ++ [op]))) := by
  decide +kernel

theorem reversed_phase_rejected : SystemEncoder.validate env block code
    ((segment Baseline.ops).map fun op ↦ match op.kind with
      | .gate1q 1 => {op with kind := .gate1q 4}
      | _ => op) = false := by
  decide +kernel

theorem operand_order_retained : SystemEncoder.validate env block code
    ((segment Baseline.ops).map fun op ↦ match op.kind with
      | .gate2q 0 =>
        {op with qubits := [⟨.anc, .lit 1, none, none⟩, ⟨.anc, .lit 0, none, none⟩]}
      | _ => op) = false := by
  decide +kernel

theorem block_offset_and_register :
    SystemEncoder.wire (n := 0) ⟨.data, 37⟩ (.data, 38) = some 1 ∧
    SystemEncoder.wire (n := 0) ⟨.data, 37⟩ (.data, 36) = none ∧
    SystemEncoder.wire (n := 0) ⟨.data, 37⟩ (.data, 39) = none ∧
    SystemEncoder.wire (n := 0) ⟨.data, 37⟩ (.anc, 38) = none ∧
    (SystemEncoder.tokenOf env (SystemEncoder.Block.mk .patch 0)
      {h with qubits := [⟨.patch, .lit 0, none, none⟩]} :
        Option (SystemEncoder.Token 0)).isNone := by
  decide +kernel

#verify_clean accepted
#verify_clean baseline
#verify_clean slowRoute
#verify_clean slowDecode
#verify_clean slowPrepare
#verify_clean malformed_rejected
#verify_clean cannot_hide_operation
#verify_clean reversed_phase_rejected
#verify_clean operand_order_retained
#verify_clean block_offset_and_register

end FormalRV.Examples.EncoderPhase.Strict
