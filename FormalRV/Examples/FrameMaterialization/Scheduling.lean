import FormalRV.Examples.FrameMaterialization.Certificate
import FormalRV.QParamSpecSys.LowerBounds.SourceScheduleBounds

/-! A separately authored parallel schedule closes the measured slack at n=3. Its upper
certificate is concrete. Its matching lower bound comes from three mandatory uses of data 2
in the source CFG and is independent of the emitted loop period. Compiler inference of this
transformation remains separate from these checked candidates. -/
namespace FormalRV.Examples.FrameMaterialization.Scheduling

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg
open FormalRV.QParamPPM.Instrument SystemInstrument Certificate
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace SlowParallel
sys_certify_scheduled_resources from "FormalRV/Examples/FrameMaterialization/slow_parallel.sysprog"
end SlowParallel
namespace FastParallel
sys_certify_scheduled_resources from "FormalRV/Examples/FrameMaterialization/fast_parallel.sysprog"
end FastParallel

def candidate (faster : Bool) := if faster then FastParallel.program else SlowParallel.program
def candidateRaw (faster : Bool) := if faster then FastParallel.raw else SlowParallel.raw
def timing (faster : Bool) := if faster then Fast.timing else Slow.timing

theorem upper_bounds :
    TextResourceAudit.ScheduledMatches SlowParallel.certificate 3 2100 ∧
    TextResourceAudit.ScheduledMatches FastParallel.certificate 3 750 := by decide +kernel

theorem same_quantum (faster : Bool) (state : State (AddressedPauliMatrix.Density 3)) :
    execute backend (candidate faster).gadgets bindings 32 env 0 (candidate faster).body state =
      execute backend (program faster).gadgets bindings 32 env 0 (program faster).body state := by
  rw [full_quantum]
  have expanded := SystemFrameNative.materialized space fallback fallbackCheck
    (SystemFrameNative.physical_succeeds coordinates) env
    (SystemNativeSubstitution.compatible coordinates env) (candidate faster).gadgets bindings
    32 32 (by omega) (candidate faster).body (candidateRaw faster)
    (by cases faster <;> decide +kernel) (by cases faster <;> decide +kernel)
    (fun _ _ _ _ ↦ .error .unsupportedLeaf)
  change execute backend (candidate faster).gadgets bindings 32 env 0 (candidate faster).body =
    run backend (fun _ _ _ _ ↦ .error .unsupportedLeaf) env 0
      (Materialize.asProgram (candidateRaw faster)) at expanded
  rw [expanded]
  have quantum := SystemFrameNativeWord.execute_signed space env (candidateRaw faster)
    (words faster)
    (by cases faster <;> decide +kernel) (word_widths faster) fallback
    (fun _ _ _ _ ↦ .error .unsupportedLeaf) 0 state
  rw [word_product] at quantum
  exact quantum

def critical (faster : Bool) : List (Fin (raw faster).length) :=
  [⟨3, by cases faster <;> decide +kernel⟩, ⟨4, by cases faster <;> decide +kernel⟩,
    ⟨5, by cases faster <;> decide +kernel⟩]

theorem mandatory_path (faster : Bool) :
    SourceScheduleBounds.Path env (raw faster) (critical faster) :=
  SourceScheduleBounds.same_key_path (key := (.data, 2))
    (by cases faster <;> decide +kernel) (by cases faster <;> decide +kernel)

/-- Every source-order-preserving legal retiming pays for all three occupied frame windows.
The premise is weaker than full machine admission, so the bound also holds for every fully
admitted schedule; no emitted start or period is used in its cost. -/
theorem every_schedule_lower (faster : Bool)
    (schedule : SourceScheduleBounds.Retiming env (raw faster))
    (before after : Lifetimes.Ledger)
    (legal : Lifetimes.run (timing faster) env schedule.ops before = some after) :
    (if faster then 750 else 2100) ≤
      TextResourceAudit.completionNs (timing faster) env schedule.ops := by
  have bound := SourceScheduleBounds.path_lower schedule legal (mandatory_path faster)
  have cost : SourceScheduleBounds.cost (timing faster) env (raw faster) (critical faster) =
      (if faster then 750 else 2100) := by cases faster <;> decide +kernel
  rwa [cost] at bound

#verify_clean upper_bounds
#verify_clean same_quantum
#verify_clean mandatory_path
#verify_clean every_schedule_lower

end FormalRV.Examples.FrameMaterialization.Scheduling
