import FormalRV.Compile.System.Physical.SystemMixedOrdering
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Complete chronological equivalence for mixed measurement, decoder, conditional Y,
routing, repeated H, CNOT and Z instructions. Two explicit machines give distinct budgets. -/
namespace FormalRV.Examples.MixedFrameOrdering

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemPhysicalArena SystemInstrument SystemInstrumentOutcomes
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/MixedFrameOrdering/slow.sysprog"
end Slow
namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/MixedFrameOrdering/fast.sysprog"
end Fast

def space : Space := ⟨0, 4⟩
def arena : SystemEncoder.Block 2 := ⟨.data, 0⟩
def placement : Certificate space arena := (certify space arena).get (by decide +kernel)
def program (faster : Bool) := if faster then Fast.program else Slow.program
def raw (faster : Bool) := if faster then Fast.raw else Slow.raw
def ordered (faster : Bool) := if faster then Fast.ops else Slow.ops
def env : Environment := Materialize.envOf []
noncomputable def fallback := SystemNativeInstrument.leaf placement
noncomputable def backend := SystemFrameNative.leaf space fallback
def fallbackCheck (env : Environment) (op : SysOp) :=
  (SystemNativeIdentity.read placement env op).isSome

theorem checked (faster : Bool) : SystemMixedOrdering.audit placement env (raw faster) = true := by
  cases faster <;> decide +kernel

theorem expanded (faster : Bool) :
    Materialize.materialize 32 [] (program faster).gadgets (program faster).body =
      some (raw faster) ∧ (raw faster).all (SystemFrameNative.check space fallbackCheck env) = true
      := by cases faster <;> decide +kernel

theorem source_execution (faster : Bool) (calls : Calls (AddressedPauliMatrix.Density 4)) :
    execute backend (program faster).gadgets [] 32 env 0 (program faster).body =
      run backend calls env 0 (Materialize.asProgram (raw faster)) :=
  SystemFrameNative.materialized space fallback fallbackCheck
    (SystemFrameNative.physical_succeeds placement) env
    (SystemNativeSubstitution.compatible placement env) (program faster).gadgets []
    32 32 (by omega) (program faster).body (raw faster) (expanded faster).1
    (expanded faster).2 calls

/-- Every input matrix and record state is covered; no successful-run hypothesis is supplied. -/
theorem chronological (faster : Bool) (state : State (AddressedPauliMatrix.Density 4)) :
    unordered (run backend (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
      (Materialize.asProgram (ordered faster)) state) =
    unordered (execute backend (program faster).gadgets [] 32 env 0
      (program faster).body state) := by
  rw [source_execution faster (fun _ _ _ _ ↦ .error .unsupportedLeaf)]
  cases faster with
  | false =>
    change unordered (run backend _ env 0 (Materialize.asProgram Slow.ops) state) = _
    rw [Slow.selected]
    exact SystemMixedOrdering.scheduled placement Slow.schedule Slow.execution.orderPreserved
      (checked false) _ 0 state
  | true =>
    change unordered (run backend _ env 0 (Materialize.asProgram Fast.ops) state) = _
    rw [Fast.selected]
    exact SystemMixedOrdering.scheduled placement Fast.schedule Fast.execution.orderPreserved
      (checked true) _ 0 state

theorem resources : TextResourceAudit.ScheduledMatches Slow.certificate 4 2300 ∧
    TextResourceAudit.ScheduledMatches Fast.certificate 4 1250 := by decide +kernel

theorem actual_reordering : (raw false).map (fun op ↦ op.startAt.toNs env) =
    [0, 700, 1800, 0, 900, 1030, 1160, 1430] ∧
    (ordered false).map (fun op ↦ op.startAt.toNs env) =
    [0, 0, 700, 900, 1030, 1160, 1430, 1800] := by decide +kernel

def guarded : SysOp :=
  { kind := .pauliFrameUpdate, qubits := [⟨.data, .lit 1, none, some 1⟩],
    reads := [⟨.lit 0, .lit 0, .c⟩], startAt := ⟨.lit 1800, .ns⟩ }

theorem controls :
    SystemFramePairs.check env guarded ⟨.plus, [.I, .Y, .I, .I]⟩
      (.measure (0 : Fin 4) .c 0) = false ∧
    SystemFramePairs.check env guarded ⟨.plus, [.I, .Y, .I, .I]⟩
      (.single (1 : Fin 4) .h) = false ∧
    SystemFramePairs.check env guarded ⟨.plus, [.I, .Y, .I, .I]⟩
      (.cnot (2 : Fin 4) 3) = true ∧
    SystemMixedOrdering.audit placement env
      [{guarded with qubits := [⟨.data, .lit 1, none, some 99⟩]}] = false := by decide +kernel

theorem machine_controls :
    MachineContract.check Slow.timing env {Slow.supply with qubits := 3} 4 Slow.ops = false ∧
    MachineContract.check Slow.timing env {Slow.supply with decoders := 0} 4 Slow.ops = false ∧
    MachineContract.check Fast.timing env {Fast.supply with gates := 0} 4 Fast.ops = false ∧
    MachineContract.check Slow.timing env
      {Slow.supply with classicalBitsPerUs := 1} 4 Slow.ops = false ∧
    MachineContract.check Fast.timing env
      {Fast.supply with routedQubitsPerUs := 3} 4 Fast.ops = false ∧
    (Protocol.run {Slow.timing with decoderLatencyNs := 1101} env Slow.ops
      (Protocol.initial [])).isNone = true := by decide +kernel

#verify_clean checked
#verify_clean expanded
#verify_clean source_execution
#verify_clean chronological
#verify_clean resources
#verify_clean actual_reordering
#verify_clean controls
#verify_clean machine_controls

end FormalRV.Examples.MixedFrameOrdering
