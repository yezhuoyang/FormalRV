import FormalRV.Compile.System.Physical.SystemFrameChart
import FormalRV.Compile.System.Physical.SystemFrameLocalChart
import FormalRV.Examples.FrameExecution.Spectators

/-! Full conditional-frame execution in two native caller layouts. Local quantum proofs are
reused without expanding matrices; extra live data are charged by separate resource certificates.
Unused ancilla namespace capacity fixes coordinates and is not counted as allocated storage. -/
namespace FormalRV.Examples.FrameNativeChart

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrument SystemInstrumentTransport
open FormalRV.Examples.FrameExecution
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace SlowTaken
sys_certify_scheduled_resources from "FormalRV/Examples/FrameNativeChart/slow_taken.sysprog"
end SlowTaken
namespace SlowSkipped
sys_certify_scheduled_resources from "FormalRV/Examples/FrameNativeChart/slow_skipped.sysprog"
end SlowSkipped
namespace FastTaken
sys_certify_scheduled_resources from "FormalRV/Examples/FrameNativeChart/fast_taken.sysprog"
end FastTaken
namespace FastSkipped
sys_certify_scheduled_resources from "FormalRV/Examples/FrameNativeChart/fast_skipped.sysprog"
end FastSkipped

sys_def slow from "FormalRV/Examples/FrameNativeChart/slow.sysprog"
sys_def fast from "FormalRV/Examples/FrameNativeChart/fast.sysprog"

def program (faster : Bool) := if faster then fast else slow
def space (faster : Bool) : Space := if faster then ⟨2, 9⟩ else ⟨1, 8⟩
def arena : SystemEncoder.Block 5 := ⟨.data, 0⟩
def coordinates (faster : Bool) : Certificate (space faster) arena :=
  (certify (space faster) arena).get (by cases faster <;> decide +kernel)

theorem actual_body (faster : Bool) : (program faster).body = QuantumControls.target faster := by
  cases faster <;> rfl

theorem declared_layout (faster : Bool) :
    ofTotals (program faster).env ((program faster).totals.get
      (by cases faster <;> decide +kernel)) = space faster := by
  cases faster <;> rfl

theorem chart_checked (faster : Bool) (n : Fin 3) :
    SystemInstrumentAudit.check (fun env _ op ↦ SystemFrameChart.check (coordinates faster) env op)
      (fun _ _ _ ↦ false) (QuantumControls.env n) 0 (program faster).body = true := by
  apply SystemFrameLocalChart.audited
  fin_cases n <;> cases faster <;> decide +kernel

noncomputable def branches (faster : Bool) (n : Fin 3) :
    SystemInstrumentSummary.Summary (SystemFrameChart.FramedDensity (coordinates faster)) :=
  fun state ↦ [Spectators.branch n false false state, Spectators.branch n false true state,
    Spectators.branch n true false state, Spectators.branch n true true state]

/-- Complete successful native results for arbitrary caller matrices and records. The four
outcome matrices are obtained by transporting the already-proved local branch summary. -/
theorem full_execution (faster : Bool) (n : Fin 3)
    (state : State (AddressedPauliMatrix.Density (space faster).width)) :
    execute (SystemFrameChart.native (coordinates faster)) [] [] 0 (QuantumControls.env n) 0
        (program faster).body state =
      .ok (SystemGadgetSummary.nativeOutput (coordinates faster) (branches faster n) state) := by
  apply SystemFrameChart.summary (coordinates faster) [] [] 0 (QuantumControls.env n) 0
    (program faster).body (fun _ _ _ ↦ false)
    (fun _ _ _ impossible ↦ Bool.noConfusion impossible) (chart_checked faster n)
    (branches faster n) ?_ state
  intro input
  rw [actual_body]
  exact Spectators.full_execution faster n input

theorem resource_witnesses :
    TextResourceAudit.ScheduledMatches SlowTaken.certificate 8 7500 ∧
    TextResourceAudit.ScheduledMatches SlowSkipped.certificate 8 5500 ∧
    TextResourceAudit.ScheduledMatches FastTaken.certificate 9 4500 ∧
    TextResourceAudit.ScheduledMatches FastSkipped.certificate 9 4000 := by decide +kernel

def frame (q : Nat) : SysOp :=
  {kind := .pauliFrameUpdate, qubits := [⟨.data, .lit q, none, some 0⟩],
    startAt := ⟨.lit 0, .ns⟩}

theorem reader_controls :
    SystemFrameChart.check (coordinates false) (QuantumControls.env 2) (frame 0) = true ∧
    SystemFrameChart.check (coordinates true) (QuantumControls.env 2) (frame 0) = true ∧
    SystemFrameChart.check (coordinates false) (QuantumControls.env 2) (frame 7) = false ∧
    (SystemFrameNative.read (space false) (QuantumControls.env 2) (frame 7)).isSome = true ∧
    (SystemFrameNative.read (space false) (QuantumControls.env 2) (frame 8)).isNone = true := by
  decide +kernel

theorem machine_controls :
    MachineContract.check SlowTaken.timing SlowTaken.program.env
      {SlowTaken.supply with qubits := 7} 8 SlowTaken.ops = false ∧
    MachineContract.check FastTaken.timing FastTaken.program.env
      {FastTaken.supply with qubits := 8} 9 FastTaken.ops = false ∧
    MachineContract.check SlowTaken.timing SlowTaken.program.env
      {SlowTaken.supply with decoders := 0} 8 SlowTaken.ops = false ∧
    MachineContract.check FastTaken.timing FastTaken.program.env
      {FastTaken.supply with classicalBitsPerUs := 5} 9 FastTaken.ops = false ∧
    (Protocol.run {FastTaken.timing with decoderLatencyNs := 1501}
      FastTaken.program.env FastTaken.ops (Protocol.initial [])).isNone = true := by
  decide +kernel

#verify_clean actual_body
#verify_clean declared_layout
#verify_clean chart_checked
#verify_clean full_execution
#verify_clean resource_witnesses
#verify_clean reader_controls
#verify_clean machine_controls

end FormalRV.Examples.FrameNativeChart
