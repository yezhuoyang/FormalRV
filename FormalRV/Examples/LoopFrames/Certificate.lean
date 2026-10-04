import FormalRV.Compile.System.Physical.SystemLoopFrames
import FormalRV.Compile.System.Protocol.SystemPresence
import FormalRV.Compile.System.Physical.SystemPrepPlus
import FormalRV.Compile.Artifact.ArtifactText
import FormalRV.Compile.Artifact.ArtifactReflection
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! Changing-width R2 loop output, with a universally quantified local SSA contract and
symbolically inferred pitch. The concrete resource certificates use the authored n=3 witness.
Physical H lowering is source-linked for every n and iteration; machine admission is separate. -/
namespace FormalRV.Examples.LoopFrames.Certificate

open FormalRV.Compile FormalRV.QParamSpecSys FormalRV.System.SysProg FormalRV.QEC.Parametric
open WholeTraceSSA SystemInstrument FormalRV.QParamPPM.Instrument
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Slow
sys_certify_scheduled_resources from "FormalRV/Examples/LoopFrames/slow.sysprog"
end Slow
namespace Fast
sys_certify_scheduled_resources from "FormalRV/Examples/LoopFrames/fast.sysprog"
end Fast

artifact_text_def qecText from "FormalRV/Examples/LoopFrames/slow.qec"
artifact_qec_def qecSource := ArtifactRead.target qecText

theorem source_text : ArtifactSurface.significantLines qecText =
    (ArtifactSurface.targetLines qecSource).dropLast :=
  ArtifactSurface.checkTargetWithoutSummary_sound qecText qecSource (by
    unfold ArtifactSurface.checkTargetWithoutSummary ArtifactSurface.significantChars
    delta qecText
    rw [String.toList_ofList]
    decide +kernel)

def env (n i : Nat) : Environment := fun name ↦
  if name = "n" then n else if name = "i" then i else 0

def widths : Fin 6 → IdxExpr := fun space ↦
  if space = 2 then .add (.var "i") (.lit 1) else .lit 0

def pitches : SystemLoopFrames.Pitches "i" (.lit 0) (.var "n") widths :=
  (SystemLoopFrames.infer "i" (.lit 0) (.var "n") widths).get (by decide +kernel)

def localOps (i : Nat) : List SysOp :=
  SystemPresence.acquire (.lit 0) (.lit (i + 1)) (.lit 0) ::
    ((List.range (i + 1)).map (fun j ↦ SystemPrepPlus.hOp (.lit j) (.lit (1700 + j * 130))) ++
      [SystemPresence.retire (.lit 0) (.lit (i + 1)) (.lit (1700 + (i + 1) * 130))])

theorem local_history (valuation : Environment) (i : Nat) :
    identities valuation (localOps i) =
      (List.range (i + 1)).map (fun j ↦ (⟨2, j⟩ : Identity)) := by
  simp [localOps, SystemPresence.acquire, SystemPresence.retire, SystemPrepPlus.hOp,
    identities, allocations, ProtocolSSA.writes, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.keysOf, Lifetimes.siteKeys, SystemSites.encode_keys,
    Protocol.recordKeys, List.flatMap_map, Function.comp_def, quantum, nexpr_eval]

theorem local_contract (valuation : Environment) (i : Nat) :
    CursorSSA.Certificate valuation 0 (fun space ↦ if space = 2 then i + 1 else 0)
      (localOps i) := by
  constructor
  · apply WholeTraceSSA.complete
    rw [local_history]
    exact List.nodup_range.map (fun a b same ↦ congrArg Identity.index same)
  · intro key member
    rw [local_history] at member
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
    exact ⟨Nat.zero_le _, by simpa using List.mem_range.mp hj⟩

/-- Every loop size and every caller cursor is covered without unrolling the loop proof. -/
theorem all_sizes (n : Nat) (base : CursorSSA.Cursor) :
    CursorSSA.Certificate (env n 0) base
      (fun space ↦ n * (pitches.upper space).eval (env n 0))
      (SystemLoopFrames.iterations n base
        (fun space ↦ (pitches.upper space).eval (env n 0)) localOps) := by
  apply pitches.certify (env n 0) base localOps
  intro i _
  have values : (fun space ↦ (widths space).eval (IndexScope.bind (env n 0) "i" i)) =
      (fun space ↦ if space = 2 then i + 1 else 0) := by
    funext space
    by_cases chosen : space = 2 <;> simp [widths, chosen, nexpr_eval, IndexScope.bind]
  simp only [nexpr_eval, Nat.zero_add]
  rw [values]
  exact local_contract (env n 0) i

def model := SystemLoopFrames.iterations 3 0
  (fun space ↦ (pitches.upper space).eval (env 3 0)) localOps

/-- Compare complete birth histories, including the compiler's optional allocation/retirement
wrappers. This is SSA linkage, not an assertion that model timestamps equal emitted timestamps. -/
theorem actual_history : identities Slow.program.env Slow.raw =
    identities (env 3 0) model := by decide +kernel

theorem actual_ssa_from_local_contracts : WholeTraceSSA.check Slow.program.env Slow.raw = true := by
  apply WholeTraceSSA.complete
  rw [actual_history]
  exact WholeTraceSSA.checked (all_sizes 3 0).ssa

def sourceBand : FormalRV.QParamQEC.Syntax.Band := match qecSource.body with
  | .forRange _ _ _ (.seq _ (.stmt (.prepPlus band))) => band
  | _ => ⟨.lit 0, .lit 0⟩

def preparation : SysProg := match Slow.program.body with
  | .forRange _ _ _ _ (.seq _ (.seq body _)) => body
  | _ => .skip

def base : IdxExpr := .mul (.var "i") (.add (.sub (.var "n") (.lit 1)) (.lit 1))
def start : IdxExpr := match preparation with
  | .forRange _ _ _ _ (.op op) => op.startAt.value
  | _ => .lit 0

theorem preparation_linked (n i : Nat) : SystemPrepPlus.checkAt ["n", "i"] (env n i)
    sourceBand base start Slow.timing.gate1qNs preparation = true := by
  change (true && true && true && decide (i + 1 = i + 1 - 0)) = true
  simp

theorem preparation_execution {width : Nat} (arena : SystemEncoder.Block width)
    (n i offset : Nat) (calls : Calls (Matrix (Fin (2 ^ (width + 2)))
      (Fin (2 ^ (width + 2))) ℂ)) :
    run (SystemPhysicalInstrument.leaf arena) calls (env n i) offset preparation =
      runIndices (fun j ↦ SystemPhysicalInstrument.leaf arena (env n i)
        (offset + j * Slow.timing.gate1qNs)
        (SystemPrepPlus.hOp (.lit (base.eval (env n i) + j)) (.lit (start.eval (env n i)))))
        (List.range (i + 1)) := by
  simpa [sourceBand, nexpr_eval, env] using
    SystemPrepPlus.checked_execution ["n", "i"] (env n i) arena sourceBand base start
      Slow.timing.gate1qNs preparation (preparation_linked n i) offset calls

theorem hand_resources :
    TextResourceAudit.ScheduledMatches Slow.certificate 3 6270 ∧
    TextResourceAudit.ScheduledMatches Fast.certificate 3 3330 := by decide +kernel

theorem machine_sensitive :
    MachineContract.check Slow.timing Slow.program.env
      {Slow.supply with ancillaQubitsPerUs := 1} 3 Slow.ops = false ∧
    MachineContract.check Fast.timing Fast.program.env
      {Fast.supply with ancillaQubitsPerUs := 3} 3 Fast.ops = false := by decide +kernel

def period : Time := match Slow.program.body with
  | .forRange _ _ _ period _ => period
  | _ => ⟨.lit 0, .ns⟩

/-- The actual compiler's address and time pitches agree with the universal local-frame rule
on every reached trip, including the source-dependent allocation and H-loop widths. -/
theorem compiler_pitches (n i : Nat) (inside : i < n) :
    base.eval (env n i) = i * n ∧
    period.toNs (env n i) = 1700 + n * 130 ∧
    (pitches.upper 2).eval (env n 0) = n := by
  change i * (n - 1 + 1) = i * n ∧
    (1 - (1 - (n - 1 + 1))) * 1700 + (n - 1 + 1) * 130 = 1700 + n * 130 ∧
    n - 1 + 1 = n
  have positive : 0 < n := by omega
  have width : n - 1 + 1 = n := by omega
  have present : 1 - (1 - n) = 1 := by omega
  simp [width, present]

theorem physical_success : SystemInstrumentSequence.Succeeds
    (execute (SystemPhysicalInstrument.leaf (⟨.anc, 0⟩ : SystemEncoder.Block 7))
      [] [] 0 Slow.program.env 0 Slow.program.body) := by
  apply SystemInstrumentSuccess.execute_checked _ [] [] 0
    (fun env _ op ↦ (SystemPhysicalInstrument.read env (⟨.anc, 0⟩ : SystemEncoder.Block 7)
      op).isSome) (fun _ _ _ ↦ false)
  · exact SystemPhysicalSuccess.leaf_succeeds _
  · intro _ _ _ impossible
    cases impossible
  · decide +kernel

/-- The candidate may reorder and retime every instruction. Its own full machine certificate
is required; the compiler's particular slot timestamps are not premises of this lower bound. -/
theorem every_slow_schedule (program : SysProg)
    (candidate : VerifiedResources.Certificate
      Slow.timing Slow.program.env Slow.supply [] 0 program)
    (same : ProgramResourceBounds.SameInstructions Slow.ops candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows Slow.timing Slow.program.env candidate.ops,
      window.2.1 ≤ finish) : 4250 ≤ finish := by
  have bound := ProgramResourceBounds.every_schedule_work_floor Slow.ops candidate same
    .ancilla finish ends
  change 8500 ≤ 2 * finish at bound
  omega

theorem every_fast_schedule (program : SysProg)
    (candidate : VerifiedResources.Certificate
      Fast.timing Fast.program.env Fast.supply [] 0 program)
    (same : ProgramResourceBounds.SameInstructions Fast.ops candidate.ops) (finish : Nat)
    (ends : ∀ window ∈ MachineContract.traceWindows Fast.timing Fast.program.env candidate.ops,
      window.2.1 ≤ finish) : 2025 ≤ finish := by
  have bound := ProgramResourceBounds.every_schedule_work_floor Fast.ops candidate same
    .ancilla finish ends
  change 8100 ≤ 4 * finish at bound
  omega

#verify_clean source_text
#verify_clean local_history
#verify_clean local_contract
#verify_clean all_sizes
#verify_clean actual_history
#verify_clean actual_ssa_from_local_contracts
#verify_clean preparation_linked
#verify_clean preparation_execution
#verify_clean hand_resources
#verify_clean machine_sensitive
#verify_clean compiler_pitches
#verify_clean physical_success
#verify_clean every_slow_schedule
#verify_clean every_fast_schedule

end FormalRV.Examples.LoopFrames.Certificate
