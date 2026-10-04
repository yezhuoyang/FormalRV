import FormalRV.Compile.System.Physical.SystemLocalMixedOrdering
import FormalRV.Examples.MixedFrameOrdering.Certificate

/-! The mixed scheduling example at arbitrary caller capacities. Quantum verification uses
only four local wires; two parsed billion-identity files also receive full resource certificates. -/
namespace FormalRV.Examples.MixedFrameOrdering.Sparse

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrument SystemInstrumentOutcomes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def callerSpace (ancillas spectators : Nat) : Space := ⟨ancillas, 4 + spectators⟩

def caller (ancillas spectators : Nat) : Certificate (callerSpace ancillas spectators) arena :=
  ⟨Or.inr rfl, by simp [arena, callerSpace, Space.capacity]⟩

theorem checked (faster : Bool) : SystemLocalMixedOrdering.audit arena env (raw faster) = true := by
  cases faster <;> decide +kernel

/-- No caller-sized Boolean check is evaluated to derive native admission. -/
theorem native_checked (ancillas spectators : Nat) (faster : Bool) :
    SystemMixedOrdering.audit (caller ancillas spectators) env (raw faster) = true :=
  SystemLocalMixedOrdering.audited (caller ancillas spectators) env (raw faster) (checked faster)

noncomputable def backend (ancillas spectators : Nat) :=
  SystemFrameNative.leaf (callerSpace ancillas spectators)
    (SystemNativeInstrument.leaf (caller ancillas spectators))

theorem source_execution (ancillas spectators : Nat) (faster : Bool)
    (calls : Calls (AddressedPauliMatrix.Density (callerSpace ancillas spectators).width)) :
    execute (backend ancillas spectators) (program faster).gadgets [] 32 env 0
      (program faster).body =
    run (backend ancillas spectators) calls env 0 (Materialize.asProgram (raw faster)) :=
  SystemLocalMixedOrdering.materialized (caller ancillas spectators) env
    (program faster).gadgets [] 32 32 (by omega) (program faster).body (raw faster)
    (expanded faster).1 (checked faster) calls

/-- This is a universal quantum equivalence, including arbitrary spectator entanglement. -/
theorem chronological (ancillas spectators : Nat) (faster : Bool)
    (state : State (AddressedPauliMatrix.Density (callerSpace ancillas spectators).width)) :
    unordered (run (backend ancillas spectators) (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
      (Materialize.asProgram (ordered faster)) state) =
    unordered (execute (backend ancillas spectators) (program faster).gadgets [] 32 env 0
      (program faster).body state) := by
  rw [source_execution ancillas spectators faster (fun _ _ _ _ ↦ .error .unsupportedLeaf)]
  cases faster with
  | false =>
    change unordered (run _ _ env 0 (Materialize.asProgram Slow.ops) state) = _
    rw [Slow.selected]
    exact SystemLocalMixedOrdering.scheduled (caller ancillas spectators)
      Slow.schedule Slow.execution.orderPreserved (checked false) _ 0 state
  | true =>
    change unordered (run _ _ env 0 (Materialize.asProgram Fast.ops) state) = _
    rw [Fast.selected]
    exact SystemLocalMixedOrdering.scheduled (caller ancillas spectators)
      Fast.schedule Fast.execution.orderPreserved (checked true) _ 0 state

namespace BillionSlow
sys_certify_scheduled_resources from "FormalRV/Examples/MixedFrameOrdering/sparse_slow.sysprog"
end BillionSlow
namespace BillionFast
sys_certify_scheduled_resources from "FormalRV/Examples/MixedFrameOrdering/sparse_fast.sysprog"
end BillionFast

theorem billion_layout :
    BillionSlow.program.body = (program false).body ∧
    BillionFast.program.body = (program true).body ∧
    BillionSlow.raw = raw false ∧ BillionFast.raw = raw true ∧
    ofTotals BillionSlow.program.env BillionSlow.totals = callerSpace 1000000000 0 ∧
    ofTotals BillionFast.program.env BillionFast.totals = callerSpace 1000000000 0 := by
  decide +kernel

theorem billion_resources : TextResourceAudit.ScheduledMatches BillionSlow.certificate 4 2300 ∧
    TextResourceAudit.ScheduledMatches BillionFast.certificate 4 1250 := by decide +kernel

def shiftedArena : SystemEncoder.Block 2 := ⟨.data, 3⟩
def shifted : Certificate (⟨2, 9⟩ : Space) shiftedArena := ⟨Or.inr rfl, by decide +kernel⟩
def shiftedFrame : SysOp :=
  { guarded with qubits := [⟨.data, .lit 4, none, some 1⟩] }
def shiftedGate : SysOp :=
  { kind := .gate1q 0, qubits := [⟨.data, .lit 5, none, none⟩], startAt := ⟨.lit 0, .ns⟩ }

theorem shifted_controls :
    SystemLocalMixedOrdering.audit shiftedArena env [shiftedFrame, shiftedGate] = true ∧
    SystemFrameNative.read ⟨2, 9⟩ env shiftedFrame =
      some ⟨.plus, [.I, .I, .I, .I, .I, .I, .Y, .I, .I, .I, .I]⟩ ∧
    SystemLocalMixedOrdering.audit shiftedArena env
      [{shiftedFrame with qubits := [⟨.data, .lit 2, none, some 1⟩]}] = false ∧
    (SystemFrameNative.read ⟨2, 9⟩ env
      {shiftedFrame with qubits := [⟨.data, .lit 2, none, some 1⟩]}).isSome = true := by
  decide +kernel

#verify_clean checked
#verify_clean native_checked
#verify_clean source_execution
#verify_clean chronological
#verify_clean billion_layout
#verify_clean billion_resources
#verify_clean shifted_controls

end FormalRV.Examples.MixedFrameOrdering.Sparse
