import FormalRV.Examples.EncoderPhase.PhysicalExecution

/-! Fail-closed physical decoding checks, independently of the source-region and resource
checks. These controls target malformed leaf metadata and unsupported physical operations. -/
namespace FormalRV.Examples.EncoderPhase.PhysicalControls

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemPhysicalInstrument PhysicalExecution

def allocation : SysOp := Baseline.ops[0]
def measurement : SysOp := Baseline.ops[10]
def decoder : SysOp := Baseline.ops[12]

def rejected : List SysOp := [
  { allocation with kind := .requestAncilla (.lit 0) },
  { allocation with kind := .requestAncilla (.lit 3) },
  { allocation with qubits := [] },
  { allocation with adaptive := true },
  { allocation with qubits := allocation.qubits ++ allocation.qubits },
  { allocation with kind := .requestMagic 0 },
  { allocation with kind := .idleExtract (.lit 1) (.lit 1) },
  { measurement with kind := .measure 2 },
  { measurement with writes := [] },
  { measurement with writes := measurement.writes ++ measurement.writes },
  { measurement with reads := measurement.writes },
  { decoder with kind := .decodeSyndrome (.lit 0) },
  { decoder with reads := [] },
  { decoder with writes := decoder.reads },
  { decoder with qubits := measurement.qubits }]

theorem malformed_rejected : rejected.all
    (fun op ↦ (read Automatic.env block op).isNone) = true := by decide +kernel

theorem outside_block_rejected : Baseline.ops.all (fun op ↦
    (read Automatic.env (SystemEncoder.Block.mk .anc 20 : SystemEncoder.Block 1) op).isNone ||
      decide (op.qubits.isEmpty)) = true := by decide +kernel

theorem normalized_execution_nonempty (state : SystemInstrumentQuantum.DensityState (Fin 8))
    (positive : SystemInstrumentQuantum.Positive state)
    (normalized : SystemInstrumentQuantum.weight state = 1) :
    ∃ outputs, SystemInstrument.execute (leaf block) [] [] 0 Automatic.env 0
        Baseline.program.body state = .ok outputs ∧ outputs ≠ [] ∧
      (outputs.map SystemInstrumentQuantum.weight).sum = 1 := by
  obtain ⟨outputs, ran, _, mass⟩ := all_profiles_conserve.1 state positive
  refine ⟨outputs, ran, ?_, mass.trans normalized⟩
  intro empty
  subst outputs
  simp [normalized] at mass

#verify_clean malformed_rejected
#verify_clean outside_block_rejected
#verify_clean normalized_execution_nonempty

end FormalRV.Examples.EncoderPhase.PhysicalControls
