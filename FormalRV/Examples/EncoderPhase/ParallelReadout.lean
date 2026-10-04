import FormalRV.Compile.System.Physical.SystemNativeCommutation
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.LowerBounds.ProtocolCausalBounds

/-! A complete four-operation text audit, with a deliberate permutation of public measurement
branches. Two readouts and two decoder jobs run in parallel; all machine admission remains
attached to the original timestamps. This is an ideal readout example, not a source QEC proof. -/
namespace FormalRV.Examples.EncoderPhase.ParallelReadout

set_option autoImplicit false

open FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys
open FormalRV.QParamPPM.Instrument SystemInstrument SystemInstrumentQuantum
open SystemNativeIdentity SystemPhysicalArena SystemInstrumentOutcomes

sys_certify_scheduled_resources from "FormalRV/Examples/EncoderPhase/parallel_readout.sysprog"

def arena : SystemEncoder.Block 0 := ⟨.data, 0⟩
def space : Space := ofTotals program.env totals
def placement := (certify space arena).get (by decide +kernel)

def actions (i : Fin raw.length) : Identity space.width :=
  if i.val = 0 then .measure ⟨0, by decide +kernel⟩ .m 0
  else if i.val = 2 then .measure ⟨1, by decide +kernel⟩ .m 1
  else .service

theorem read_actions : ∀ i, read placement program.env (raw.get i) = some (actions i) := by
  decide +kernel

def reverseTies := (IndexedSchedule.read program.env raw [2, 0, 3, 1]).get (by decide +kernel)

theorem dependency_order : ScheduledResources.preservesNamedOrder program.env raw reverseTies =
    true := by decide +kernel

theorem inverted_actions : ∀ i j : Fin raw.length, i.val < j.val →
    SystemInstrumentOutcomes.Commutes (actions i).step (actions j).step := by
  intro i j before
  fin_cases i <;> fin_cases j <;> try omega
  all_goals dsimp only [actions, Fin.val_zero, Fin.val_one, Fin.isValue, ↓reduceIte]
  all_goals first
    | exact SystemNativeCommutation.service_left _
    | exact SystemNativeCommutation.service_right _
    | exact SystemNativeCommutation.measurements _ _ (by decide +kernel)
        _ _ _ _ (by decide +kernel)

theorem quantum_order (chosen : IndexedSchedule.Witness program.env raw)
    (calls : Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram (IndexedSchedule.select raw chosen.order)) state) =
    unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0 program.body
      state) := by
  change _ = unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0
    (Materialize.asProgram raw) state)
  exact SystemNativeCommutation.scheduled placement calls 0 chosen actions read_actions
    (fun i j before _ ↦ inverted_actions i j before) state

theorem complete (calls : Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0
      (Materialize.asProgram ops) state) =
      unordered (run (SystemNativeInstrument.leaf placement) calls program.env 0 program.body
        state) ∧ TextResourceAudit.ScheduledMatches certificate 2 950 := by
  constructor
  · rw [selected]
    exact quantum_order schedule calls state
  · decide +kernel

/-- Quantifies over every retiming, not only either chronological ordering above. -/
theorem lower_bound (retimed : SourceScheduleBounds.Retiming program.env raw)
    {before after : Protocol.State}
    (legal : Protocol.run timing program.env retimed.ops before = some after) :
    950 ≤ TextResourceAudit.completionNs timing program.env retimed.ops := by
  exact ProtocolCausalBounds.source_lower retimed legal
    (a := ⟨0, by decide +kernel⟩) (b := ⟨1, by decide +kernel⟩) (by decide +kernel)
    (basis := 1) (rounds := .lit 1) (key := (.syndrome, 0))
    rfl rfl (by decide +kernel) (by decide +kernel)

theorem capacity_controls :
    MachineContract.check timing program.env {supply with decoders := 1} 2 ops = false ∧
    MachineContract.check timing program.env {supply with classicalBitsPerUs := 7} 2 ops = false ∧
    MachineContract.check timing program.env {supply with qubits := 1} 2 ops = false := by
  decide +kernel

theorem reverse_ties_admitted :
    MachineContract.check timing program.env supply 2
      (IndexedSchedule.select raw reverseTies.order) = true ∧
    (Protocol.check timing program.env []
      (Materialize.asProgram (IndexedSchedule.select raw reverseTies.order))).isSome = true := by
  decide +kernel

#verify_clean read_actions
#verify_clean dependency_order
#verify_clean inverted_actions
#verify_clean quantum_order
#verify_clean complete
#verify_clean lower_bound
#verify_clean capacity_controls
#verify_clean reverse_ties_admitted

end FormalRV.Examples.EncoderPhase.ParallelReadout
