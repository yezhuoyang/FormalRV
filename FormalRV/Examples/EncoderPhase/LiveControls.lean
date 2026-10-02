import FormalRV.Examples.EncoderPhase.LivePreparation

/-! Both mutations remain recognizable physical circuits, but fail the source-linked quantum
contract. This distinguishes quantum validation from syntax and trace-conservation checks. -/
namespace FormalRV.Examples.EncoderPhase.LiveControls

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open PhysicalExecution LivePreparation

def wrongPhase := (Baseline.ops.take 9).map fun op ↦
  match op.kind with
  | .gate1q 1 => {op with kind := .gate1q 4}
  | _ => op

def missingEntanglement := (Baseline.ops.take 9).filter fun op ↦
  match op.kind with
  | .gate2q 0 => !decide (Lifetimes.keysOf Automatic.env 1 op.qubits = [(.anc, 1), (.anc, 2)])
  | _ => true

def wrongPhaseWord :=
  (SystemPhysicalWord.read Automatic.env block (wrongPhase.drop 2)).get (by decide +kernel)

def missingEntanglementWord :=
  (SystemPhysicalWord.read Automatic.env block (missingEntanglement.drop 2)).get
    (by decide +kernel)

theorem phase_is_supported :
    (SystemPhysicalWord.read Automatic.env block (wrongPhase.drop 2)).isSome := by decide +kernel

theorem phase_fails_source : EncoderCodeContract.check ambientCode wrongPhaseWord = false := by
  decide +kernel

theorem omission_is_supported :
    (SystemPhysicalWord.read Automatic.env block (missingEntanglement.drop 2)).isSome := by
  decide +kernel

theorem omission_fails_source :
    EncoderCodeContract.check ambientCode missingEntanglementWord = false := by decide +kernel

#verify_clean phase_is_supported
#verify_clean phase_fails_source
#verify_clean omission_is_supported
#verify_clean omission_fails_source

end FormalRV.Examples.EncoderPhase.LiveControls
