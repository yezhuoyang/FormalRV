import FormalRV.QParamSys.FromSys
import FormalRV.QParamSpecSys.BoundsProofs
import FormalRV.Verifier.ProofGate

/-!
Resource checks over actual parsed examples, kept outside the general resource laws.
The extraction result concerns one region with its physical origins set to zero. The parallel
demo uses its explicit witness. Neither result certifies a complete parametric source program,
quantum execution, or physical fault tolerance. Run this file directly after regeneration:
Lake does not track the external `.sysprog` bytes.
-/

namespace FormalRV.Examples.SystemDemos.ResourceControls

open FormalRV.QParamSys FormalRV.QParamSpecSys FormalRV.System.SysProg

set_option maxRecDepth 1000000

sys_def primer from "FormalRV/Examples/Primer/primer.sysprog"
sys_def parallel from "FormalRV/Examples/SystemDemos/ParallelExtraction_d3.sysprog"
sys_def magic from "FormalRV/Examples/SystemDemos/ParallelMagic_d3.sysprog"

def timing : SysParams := paramsOfMachine FormalRV.System.Machine.surface_d3
def supply : List (String × Nat) := machineSupply FormalRV.System.Machine.surface_d3
def capacity : Res → Option Nat := capOf supply

-- Explicitly choose zero for the three extraction origins; the source AST stays parametric.
def regionEnv : String → Nat := fun _ => 0
def surfaceRound : SysProg :=
  ((primer.gadgets.find? (fun g => g.name == "surfaceRound")).map SysGadget.body).getD .skip
def surfaceTasks : List Task := tasksOfRegion timing regionEnv primer.gadgets surfaceRound

#guard (primer.gadgets.find? (fun g => g.name == "surfaceRound")).map SysGadget.formals ==
  some ["dbase", "abase", "cbase"]

/-- The extraction lookup must find a real body, rather than certify the fallback `skip`. -/
theorem surfaceRound_present : surfaceRound ≠ .skip := by decide

/-- Feasibility is checked before applying the lower-bound theorem to the actual region. -/
theorem surfaceRound_feasible :
    scheduleFeasible timing noBackground capacity surfaceTasks = true := by decide

/-- The general resource bound applies to this parsed extraction region. -/
theorem surfaceRound_bound :
    lowerBound timing capacity surfaceTasks ≤ achievedMakespan surfaceTasks :=
  BoundsProofs.lowerBound_le_achieved_region timing regionEnv primer.gadgets surfaceRound
    noBackground capacity surfaceRound_feasible

-- Check the executable bound and a deliberately delayed schedule without requiring the
-- compiler to preserve the current region's avoidable slack in future versions.
#guard criticalPathFast timing surfaceTasks <= achievedMakespan surfaceTasks
#guard !scheduleTight timing noBackground capacity
  (delayBy (lastIdx surfaceTasks) 5000 surfaceTasks)

-- This physical demonstration has a complete declared witness, unlike the parametric primer.
#guard parallel.params == ["P"]
#guard parallel.witness == [("P", 4)]
#guard (specOf timing parallel.env (resolved parallel)).peakGates == 4
#guard (overSupply timing parallel.env (resolved parallel) supply).isEmpty
#guard overSupply timing parallel.env (resolved parallel)
    (machineSupply { FormalRV.System.Machine.surface_d3 with maxParallelGates := 3 }) ==
  [("max_parallel_gates", 3, 4)]

/-- The literal parallel-magic example has four simultaneous requests in this resource model. -/
theorem magic_peak_is_four : (specOfHeader magic timing).peakMagic = 4 := by decide +kernel

/-- Its projected resource demand fits the declared factory bank. -/
theorem magic_fits_the_bank : machineFitsFile magic timing
    (machineSupply FormalRV.System.Machine.surface_d3_bank) = true := by decide +kernel

/-- Reducing that bank to one factory fails the same demand check. -/
theorem magic_does_not_fit_one_factory : machineFitsFile magic timing
    (machineSupply FormalRV.System.Machine.surface_d3) = false := by decide +kernel

/-- The explicit parallel-extraction example retains its four simultaneous decoders. -/
theorem parallel_peak_decoders_is_four : (specOfHeader parallel timing).peakDecode = 4 :=
  by decide +kernel

/-- Distance headers remain attached to the two physical demonstration artifacts. -/
theorem demonstrations_declare_distance :
    magic.header.d = some 3 ∧ parallel.header.d = some 3 := ⟨rfl, rfl⟩

#verify_clean surfaceRound_present
#verify_clean surfaceRound_feasible
#verify_clean surfaceRound_bound
#verify_clean magic_peak_is_four
#verify_clean magic_fits_the_bank
#verify_clean magic_does_not_fit_one_factory
#verify_clean parallel_peak_decoders_is_four
#verify_clean demonstrations_declare_distance

end FormalRV.Examples.SystemDemos.ResourceControls
