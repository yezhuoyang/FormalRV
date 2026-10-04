import FormalRV.Compile.System.Physical.SystemNativeExpansion
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds

/-! Two caller loops invoke two nested gadget loops on fresh identities. Both scopes use
the binder `lane`; simultaneous argument evaluation and callee scope are checked by the
general expansion theorem. The independent VM reports 4600 ns and five live qubits. -/
namespace FormalRV.Examples.EncoderPhase.NestedReadoutExecution

set_option autoImplicit false

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open SystemPhysicalArena SystemInstrumentQuantum SystemInstrumentOutcomes

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/nested_readout.sysprog"

def space := ofTotals program.env totals
def arena : SystemEncoder.Block 6 := ⟨.anc, 0⟩
def placement := (certify space arena).get (by decide +kernel)

theorem checked : SystemNativeOrdering.audit placement program.env raw = true := by
  decide +kernel

theorem instances : raw.length = 28 ∧
    (raw.filterMap fun op ↦ match op.kind with
      | .measure _ => some (Protocol.recordKeys program.env op.writes)
      | _ => none) = [[(.syndrome, 0)], [(.syndrome, 1)],
        [(.syndrome, 2)], [(.syndrome, 3)]] := by decide +kernel

theorem complete
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram ops) state) =
      unordered (SystemInstrument.execute (SystemNativeInstrument.leaf placement)
        program.gadgets program.witness 4096 program.env 0 program.body state) ∧
    TextResourceAudit.ScheduledMatches certificate 5 4600 := by
  refine ⟨?_, by decide +kernel⟩
  rw [selected]
  exact SystemNativeExpansion.scheduled placement program.env program.gadgets program.witness
    4096 4096 (by omega) program.body raw materialized checked schedule
    execution.orderPreserved calls state

theorem capacity_controls :
    MachineContract.check timing program.env {supply with qubits := 4} 5 ops = false ∧
    MachineContract.check timing program.env {supply with decoders := 1} 5 ops = false ∧
    MachineContract.check timing program.env {supply with gates := 1} 5 ops = false ∧
    MachineContract.check timing program.env {supply with classicalBitsPerUs := 7} 5 ops = false ∧
    MachineContract.check timing program.env {supply with routedQubitsPerUs := 9} 5 ops = false ∧
    MachineContract.check timing program.env {supply with ancillaQubitsPerUs := 7} 5 ops = false :=
    by
  decide +kernel

/-- A source-linked lower bound, independent of printed starts and loop periods. It is a
relaxation to the flat instruction graph and does not claim the 4600 ns upper bound is optimal. -/
theorem lower_bound (retimed : SourceScheduleBounds.Retiming program.env raw)
    {before after : Lifetimes.Ledger} {records nextRecords : Protocol.State}
    (live : Lifetimes.run timing program.env retimed.ops before = some after)
    (protocol : Protocol.run timing program.env retimed.ops records = some nextRecords) :
    2300 ≤ TextResourceAudit.completionNs timing program.env retimed.ops := by
  let occurrence (i : Fin 28) : Fin raw.length := ⟨i.val, by rw [instances.1]; exact i.isLt⟩
  have first := SourceScheduleBounds.edge_deadline retimed live
    (a := occurrence 0) (b := occurrence 1)
    ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  have second := SourceScheduleBounds.edge_deadline retimed live
    (a := occurrence 1) (b := occurrence 2)
    ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  have third := SourceScheduleBounds.edge_deadline retimed live
    (a := occurrence 2) (b := occurrence 3)
    ⟨by decide +kernel, (.anc, 0), by decide +kernel, by decide +kernel⟩
  have fourth := SourceScheduleBounds.edge_deadline retimed live
    (a := occurrence 3) (b := occurrence 4)
    ⟨by decide +kernel, (.anc, 1), by decide +kernel, by decide +kernel⟩
  have decoded := ProtocolCausalBounds.source_deadline retimed protocol
    (a := occurrence 4) (b := occurrence 6) (by decide +kernel)
    (basis := 1) (rounds := .lit 1) (key := (.syndrome, 0))
    rfl rfl (by decide +kernel) (by decide +kernel)
  have member : retimed.operation (occurrence 6) ∈ retimed.ops := List.mem_map.mpr
    ⟨occurrence 6, retimed.complete.mem_iff.mpr (List.mem_finRange _), rfl⟩
  have finish := SourceScheduleBounds.completion_member timing program.env member
  change retimed.starts (occurrence 0) + 600 ≤ retimed.starts (occurrence 1) at first
  change retimed.starts (occurrence 1) + 75 ≤ retimed.starts (occurrence 2) at second
  change retimed.starts (occurrence 2) + 400 ≤ retimed.starts (occurrence 3) at third
  change retimed.starts (occurrence 3) + 125 ≤ retimed.starts (occurrence 4) at fourth
  change retimed.starts (occurrence 4) + 250 ≤ retimed.starts (occurrence 6) at decoded
  change retimed.starts (occurrence 6) + 850 ≤ _ at finish
  omega

#verify_clean checked
#verify_clean instances
#verify_clean complete
#verify_clean capacity_controls
#verify_clean lower_bound

end FormalRV.Examples.EncoderPhase.NestedReadoutExecution
