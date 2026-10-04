import FormalRV.Examples.FrameMaterialization.Scheduling
import FormalRV.Compile.System.Physical.SystemFrameWordCertificate

/-! The quantum result of the exact chronological lists used by all four resource certificates.
Source-order execution alone does not establish this fact for a parallel candidate. -/
namespace FormalRV.Examples.FrameMaterialization.Chronological

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument Certificate Scheduling
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def operations (parallel faster : Bool) : List SysOp :=
  if parallel then (if faster then FastParallel.ops else SlowParallel.ops)
  else (if faster then Fast.ops else Slow.ops)

theorem signatures (parallel faster : Bool) :
    SystemFrameWordCertificate.signature space env (operations parallel faster) =
      some [.X, .I, .X] := by
  cases parallel <;> cases faster <;> decide +kernel

/-- Every matrix and initial record state has the same complete successful result in the
chronological executor and the actual compiler export with nested loops and calls. -/
theorem execution (parallel faster : Bool)
    (state : State (AddressedPauliMatrix.Density 3)) :
    run backend (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
        (Materialize.asProgram (operations parallel faster)) state =
      execute backend (program faster).gadgets bindings 32 env 0 (program faster).body state := by
  rw [full_quantum]
  exact SystemFrameWordCertificate.sound space env (operations parallel faster) [.X, .I, .X]
    (signatures parallel faster) fallback _ 0 state

theorem actual_interleaving :
    (operations true false).map (fun op ↦ Time.toNs env op.startAt) =
      [0, 0, 0, 700, 700, 1400] ∧
    (operations true true).map (fun op ↦ Time.toNs env op.startAt) =
      [0, 0, 0, 250, 250, 500] := by decide +kernel

theorem indexed_schedule :
    run backend (fun _ _ _ _ ↦ .error .unsupportedLeaf) SlowParallel.program.env 0
        (Materialize.asProgram
          (IndexedSchedule.select SlowParallel.raw SlowParallel.schedule.order)) =
      run backend (fun _ _ _ _ ↦ .error .unsupportedLeaf) SlowParallel.program.env 0
        (Materialize.asProgram SlowParallel.raw) :=
  SystemFrameWordCertificate.scheduled space SlowParallel.program.env SlowParallel.raw
    SlowParallel.schedule [.X, .I, .X] (by decide +kernel) (by decide +kernel) fallback _ 0

def frame (axis : Nat) : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [⟨.data, .lit 0, none, some axis⟩],
    startAt := ⟨.lit 0, .ns⟩ }

theorem strict_controls :
    SystemFrameWordCertificate.signature ⟨0, 1⟩ env [frame 0, frame 2] = some [.Y] ∧
    SystemFrameWordCertificate.signature ⟨0, 1⟩ env [frame 2, frame 0] = some [.Y] ∧
    SystemFrameWordCertificate.signature ⟨0, 1⟩ env
      [{frame 0 with reads := [⟨.lit 0, .lit 0, .c⟩]}] = none ∧
    SystemFrameWordCertificate.signature ⟨0, 1⟩ env
      [{frame 0 with kind := .gate1q 0}] = none ∧
    SystemFrameWordCertificate.signature ⟨0, 1⟩ env [frame 99] = none := by
  decide +kernel

#verify_clean signatures
#verify_clean execution
#verify_clean actual_interleaving
#verify_clean indexed_schedule
#verify_clean strict_controls

end FormalRV.Examples.FrameMaterialization.Chronological
