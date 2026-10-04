import FormalRV.Examples.EncoderPhase.Resources
import FormalRV.Compile.System.Physical.PreparationRegion

/-! Reconstruction consumes each complete actual listing; no gate or maintenance indices are
supplied. Quantum conclusions concern the reconstructed local circuit. Full physical replay,
including register-role transport and retirement, is a separate composition obligation. -/
namespace FormalRV.Examples.EncoderPhase.Automatic

open Matrix FormalRV.Compile FormalRV.System.SysProg FormalRV.QParamSpecSys

def block : SystemEncoder.Block 0 := ⟨.anc, 0⟩
def env : String → Nat := fun _ ↦ 0

def baseline := (PreparationRegion.read code 1 true Baseline.timing env block Baseline.ops).get
  (by decide +kernel)
def slowRoute := (PreparationRegion.read code 1 true SlowRoute.timing env block SlowRoute.ops).get
  (by decide +kernel)
def slowDecode :=
  (PreparationRegion.read code 1 true SlowDecode.timing env block SlowDecode.ops).get
    (by decide +kernel)
def slowPrepare :=
  (PreparationRegion.read code 1 true SlowPrepare.timing env block SlowPrepare.ops).get
    (by decide +kernel)

theorem baseline_read : PreparationRegion.read code 1 true Baseline.timing env block Baseline.ops =
    some baseline := by exact (Option.some_get _).symm
theorem route_read : PreparationRegion.read code 1 true SlowRoute.timing env block SlowRoute.ops =
    some slowRoute := by exact (Option.some_get _).symm
theorem decoder_read :
    PreparationRegion.read code 1 true SlowDecode.timing env block SlowDecode.ops =
      some slowDecode := by exact (Option.some_get _).symm
theorem ancilla_read :
    PreparationRegion.read code 1 true SlowPrepare.timing env block SlowPrepare.ops =
      some slowPrepare := by exact (Option.some_get _).symm

theorem complete : baseline.events.map Prod.snd = Baseline.ops ∧
    slowRoute.events.map Prod.snd = SlowRoute.ops ∧
    slowDecode.events.map Prod.snd = SlowDecode.ops ∧
    slowPrepare.events.map Prod.snd = SlowPrepare.ops :=
  ⟨PreparationRegion.read_complete _ _ _ _ _ _ _ _ baseline_read,
    PreparationRegion.read_complete _ _ _ _ _ _ _ _ route_read,
    PreparationRegion.read_complete _ _ _ _ _ _ _ _ decoder_read,
    PreparationRegion.read_complete _ _ _ _ _ _ _ _ ancilla_read⟩

theorem every_branch (outcomes : List Bool) (hlen : outcomes.length = 1) :
    MaintenanceQuantum.run 2 1 env baseline.maintenance outcomes
        (EncoderMaintenance.density baseline.encoder) =
      some (if outcomes.any id then 0 else EncoderMaintenance.density baseline.encoder) :=
  PreparationRegion.read_maintained _ _ _ _ _ _ _ _ baseline_read outcomes hlen

theorem counts :
    ([PreparationRegion.Role.initial, .encoder, .maintenance, .decoder, .retirement].map
      (fun role ↦ (PreparationRegion.select role baseline.events).length)) = [1, 4, 6, 1, 1] := by
  decide +kernel

def discovered := (PreparationRegion.discover code 1 true Baseline.timing env Baseline.ops).get
  (by decide +kernel)

theorem discovered_read : PreparationRegion.read code 1 true Baseline.timing env
    discovered.1 Baseline.ops = some discovered.2 :=
  (PreparationRegion.discover_sound code 1 true Baseline.timing env Baseline.ops
    discovered.1 discovered.2 (by
      have h : PreparationRegion.discover code 1 true Baseline.timing env Baseline.ops =
          some discovered := (Option.some_get _).symm
      simpa only [Prod.mk.eta] using h)).2

theorem discovered_complete : discovered.2.events.map Prod.snd = Baseline.ops :=
  PreparationRegion.read_complete _ _ _ _ _ _ _ _ discovered_read

theorem every_service (axis : MachineContract.Axis) (time : Nat) :
    Laws.loadAt (MachineContract.weight Baseline.timing Baseline.program.env axis
      (extra := VerifiedResources.factoryDemand Baseline.factories))
      (MachineContract.traceWindows Baseline.timing Baseline.program.env
        (discovered.2.events.map Prod.snd)) time ≤
      MachineContract.capacity Baseline.supply axis := by
  rw [discovered_complete]
  exact VerifiedResources.services_fit Baseline.region axis time

theorem allocation_and_record_ssa :
    WholeTraceSSA.check Baseline.program.env (discovered.2.events.map Prod.snd) = true := by
  rw [discovered_complete]
  exact Baseline.executed_trace_ssa_checked

#verify_clean baseline_read
#verify_clean route_read
#verify_clean decoder_read
#verify_clean ancilla_read
#verify_clean complete
#verify_clean every_branch
#verify_clean counts
#verify_clean discovered_read
#verify_clean discovered_complete
#verify_clean every_service
#verify_clean allocation_and_record_ssa

end FormalRV.Examples.EncoderPhase.Automatic
