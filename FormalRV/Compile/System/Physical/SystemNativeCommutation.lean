import FormalRV.Compile.System.Physical.SystemNativeIdentity
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentCommutation
import FormalRV.QParamSpecSys.Instrument.SystemInstrumentScheduled

/-! Physical local laws for the branch-sensitive ordering rule. The ideal service law does
not authorize a resource, record-dependency or lifetime violation in the timed trace. -/
namespace FormalRV.Compile.SystemNativeCommutation

set_option autoImplicit false

open Matrix FormalRV.Framework FormalRV.PauliRotation FormalRV.QParamPPM.Instrument
open FormalRV.QParamSpecSys SystemInstrumentSequence SystemInstrumentOutcomes
open SystemInstrumentQuantum SystemInstrumentTransport SystemNativeIdentity

theorem service_left {α : Type*} (step : Step α) :
    SystemInstrumentOutcomes.Commutes pureStep step := by
  intro state
  cases h : step state <;> simp [pureStep, follow, collect, h, collect_pure]

theorem service_right {α : Type*} (step : Step α) :
    SystemInstrumentOutcomes.Commutes step pureStep :=
  fun state ↦ (service_left step state).symm

theorem succeeds {width : Nat} (action : Identity width) : Succeeds action.step := by
  intro state
  cases action <;> exact ⟨_, rfl⟩

theorem measurements {width : Nat} (q p : Fin width) (different : q ≠ p)
    (r s : FormalRV.QParamPPM.CReg) (i j : Nat) (apart : (r, i) ≠ (s, j)) :
    SystemInstrumentOutcomes.Commutes (Identity.measure q r i).step
      (Identity.measure p s j).step := by
  apply SystemInstrumentCommutation.measurements _ _ _ r s i j apart
  rw [CanonicalInjectionAxes.axis width p .z]
  exact SystemPrimitiveChannels.axis_pad_comm width q p .z different _

theorem retirement_measurement {width : Nat} (qs : List (Fin width)) (q : Fin width)
    (outside : q ∉ qs) (reg : FormalRV.QParamPPM.CReg) (index : Nat) :
    SystemInstrumentOutcomes.Commutes (Identity.retire qs).step
      (Identity.measure q reg index).step := by
  intro state
  exact congrArg unordered (SystemInstrumentCommutation.channel_measure _ _ reg index
    (SystemReadoutRetirement.disjoint_readout q .z qs outside) state)

/-- A successful strict read connects actual native leaves to the generic ordering theorem.
The caller separately supplies admission of the unchanged timed trace. -/
theorem scheduled {n : Nat} {space : SystemPhysicalArena.Space}
    {arena : SystemEncoder.Block n} (c : SystemPhysicalArena.Certificate space arena)
    {env : SystemInstrument.Environment} {raw : List FormalRV.System.SysProg.SysOp}
    (calls : SystemInstrument.Calls (Matrix (Fin (2 ^ space.width)) (Fin (2 ^ space.width)) ℂ))
    (offset : Nat) (schedule : IndexedSchedule.Witness env raw)
    (actions : Fin raw.length → Identity space.width)
    (accepted : ∀ i, read c env (raw.get i) = some (actions i))
    (commutes : ∀ i j, i.val < j.val →
      (schedule.position j).val < (schedule.position i).val →
      SystemInstrumentOutcomes.Commutes (actions i).step (actions j).step)
    (state : DensityState (Fin (2 ^ space.width))) :
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf c) calls env offset
      (Materialize.asProgram (IndexedSchedule.select raw schedule.order)) state) =
    unordered (SystemInstrument.run (SystemNativeInstrument.leaf c) calls env offset
      (Materialize.asProgram raw) state) := by
  apply SystemInstrumentScheduled.scheduled _ _ _ schedule
  · intro i
    rw [leaf_read, accepted i]
    exact succeeds _
  · intro i j before reversed
    rw [leaf_read, leaf_read, accepted i, accepted j]
    exact commutes i j before reversed

#verify_clean service_left
#verify_clean service_right
#verify_clean succeeds
#verify_clean measurements
#verify_clean retirement_measurement
#verify_clean scheduled

end FormalRV.Compile.SystemNativeCommutation
