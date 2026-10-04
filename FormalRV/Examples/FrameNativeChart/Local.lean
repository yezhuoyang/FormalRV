import FormalRV.Examples.FrameNativeChart.Certificate
import FormalRV.Compile.System.Physical.SystemFrameLocalChart

/-! The local caller check and full quantum transport are uniform in every namespace capacity.
Only the local seven-qubit reader is evaluated, even with a billion unused SSA identities. -/
namespace FormalRV.Examples.FrameNativeChart.Local

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrument SystemInstrumentTransport
open FormalRV.Examples.FrameExecution
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def callerSpace (ancillas spectators : Nat) : Space := ⟨ancillas, 7 + spectators⟩

def caller (ancillas spectators : Nat) : Certificate (callerSpace ancillas spectators) arena :=
  ⟨Or.inr rfl, by simp [arena, callerSpace, Space.capacity]⟩

sys_def sparseSlow from "FormalRV/Examples/FrameNativeChart/sparse_slow.sysprog"
sys_def sparseFast from "FormalRV/Examples/FrameNativeChart/sparse_fast.sysprog"

theorem sparse_layout :
    sparseSlow.body = (program false).body ∧ sparseFast.body = (program true).body ∧
    ofTotals sparseSlow.env (sparseSlow.totals.get (by decide +kernel)) =
      callerSpace 1000000000 1 ∧
    ofTotals sparseFast.env (sparseFast.totals.get (by decide +kernel)) =
      callerSpace 1000000000 2 := by decide +kernel

theorem checked (ancillas spectators : Nat) (faster : Bool) (n : Fin 3) :
    SystemInstrumentAudit.check
      (fun env _ op ↦ SystemFrameLocalChart.check (caller ancillas spectators) env op)
      (fun _ _ _ ↦ false) (QuantumControls.env n) 0 (program faster).body = true := by
  change SystemInstrumentAudit.check
    (fun env _ op ↦ SystemFrameLocalChart.check (caller 0 0) env op)
    (fun _ _ _ ↦ false) (QuantumControls.env n) 0 (program faster).body = true
  fin_cases n <;> cases faster <;> decide +kernel

noncomputable def branches (ancillas spectators : Nat) (n : Fin 3) :
    SystemInstrumentSummary.Summary (SystemFrameChart.FramedDensity (caller ancillas spectators)) :=
  fun state ↦ [Spectators.branch n false false state, Spectators.branch n false true state,
    Spectators.branch n true false state, Spectators.branch n true true state]

/-- Full native execution is proved for every caller size, without evaluating its matrices. -/
theorem full_execution (ancillas spectators : Nat) (faster : Bool) (n : Fin 3)
    (state : State (AddressedPauliMatrix.Density (callerSpace ancillas spectators).width)) :
    execute (SystemFrameChart.native (caller ancillas spectators)) [] [] 0 (QuantumControls.env n) 0
        (program faster).body state =
      .ok (SystemGadgetSummary.nativeOutput (caller ancillas spectators)
        (branches ancillas spectators n) state) := by
  apply SystemFrameLocalChart.summary (caller ancillas spectators) [] [] 0 (QuantumControls.env n) 0
    (program faster).body (fun _ _ _ ↦ false)
    (fun _ _ _ impossible ↦ Bool.noConfusion impossible) (checked ancillas spectators faster n)
    (branches ancillas spectators n) ?_ state
  intro input
  rw [actual_body]
  exact Spectators.full_execution faster n input

/-- A kernel-evaluated check with one billion inactive ancilla identities. This is not a
claim of one billion allocated qubits, nor a numerical simulation of that quantum state. -/
theorem billion_namespace :
    SystemInstrumentAudit.check
      (fun env _ op ↦ SystemFrameLocalChart.check (caller 1000000000 1) env op)
      (fun _ _ _ ↦ false) (QuantumControls.env 2) 0 sparseSlow.body = true ∧
    SystemInstrumentAudit.check
      (fun env _ op ↦ SystemFrameLocalChart.check (caller 1000000000 2) env op)
      (fun _ _ _ ↦ false) (QuantumControls.env 2) 0 sparseFast.body = true := by
  decide +kernel

theorem local_controls :
    SystemFrameLocalChart.check (caller 1000000000 1) (QuantumControls.env 2) (frame 0) = true ∧
    SystemFrameLocalChart.check (caller 1000000000 1) (QuantumControls.env 2) (frame 7) = false ∧
    SystemFrameLocalChart.check (caller 1000000000 1) (QuantumControls.env 2)
      {(frame 0) with qubits := [⟨.data, .lit 0, none, some 99⟩]} = false ∧
    SystemFrameLocalChart.check (caller 1000000000 1) (QuantumControls.env 2)
      {(frame 0) with qubits := (frame 0).qubits ++ (frame 0).qubits} = false := by
  decide +kernel

def shiftedArena : SystemEncoder.Block 1 := ⟨.data, 4⟩
def shifted : Certificate (⟨2, 9⟩ : Space) shiftedArena := ⟨Or.inr rfl, by decide +kernel⟩
def mixed : SysOp :=
  {kind := .pauliFrameUpdate,
    qubits := [⟨.data, .lit 4, some (.lit 5), some 1⟩, ⟨.data, .lit 6, none, some 2⟩],
    startAt := ⟨.lit 0, .ns⟩}

theorem shifted_mixed_axes :
    SystemFrameLocalChart.check shifted (QuantumControls.env 2) mixed = true ∧
    SystemFrameNative.read ⟨2, 9⟩ (QuantumControls.env 2) mixed =
      some ⟨.plus, [.I, .I, .I, .I, .I, .I, .Y, .Y, .Z, .I, .I]⟩ ∧
    SystemFrameLocalChart.check shifted (QuantumControls.env 2)
      {mixed with qubits := [⟨.data, .lit 3, some (.lit 5), some 1⟩]} = false ∧
    SystemFrameLocalChart.check shifted (QuantumControls.env 2)
      {mixed with qubits := [⟨.data, .lit 4, some (.lit 7), some 1⟩]} = false := by
  decide +kernel

#verify_clean checked
#verify_clean sparse_layout
#verify_clean full_execution
#verify_clean billion_namespace
#verify_clean local_controls
#verify_clean shifted_mixed_axes

end FormalRV.Examples.FrameNativeChart.Local
