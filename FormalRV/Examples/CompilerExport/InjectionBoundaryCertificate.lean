import FormalRV.Compile.System.Protocol.SystemMagicPreparation
import FormalRV.Examples.CompilerExport.InjectionSource
import FormalRV.QParamSpecSys.Certificate.HeaderTiming

/-!
Read back the complete current positive-T injection emitted by public rot_to_ppm, R1 and R2.
Only its actual initial allocation/delivery prefix receives a scoped preparation witness.
The complete source and system suffix remain present, including the correction Guard.

Parser observations below retain syntax scope. The pre-Guard materialization preserves traversal
order and still contains unsupported IdleExtract and an inverted pair of parent-stream times.
Neither these observations nor the preparation witness admit the complete injection, establish
the factory's encoded output state, or authorize a consuming channel.
-/

namespace FormalRV.Examples.CompilerExport.InjectionBoundaryCertificate

open FormalRV.Compile
open FormalRV.Compile.SystemMagicPreparation
open FormalRV.QParamSpecSys
open FormalRV.System.SysProg

#sys_roundtrip "compiler/examples/checked_injection.sysprog"
sys_def emitted from "compiler/examples/checked_injection.sysprog"

set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

abbrev code := InjectionSource.sourceCode
abbrev source := InjectionSource.target.body
abbrev env := emitted.env
abbrev sourceStart := InjectionSource.preparationSourceStart
abbrev operationStart := InjectionSource.preparationOperationStart

def qecEnv : TranslationValidation.Environment := {}

/-- Sequence normalization keeps every loop, call and guard in its original scope. -/
def spine : List SysProg := QParamSys.Parser.flatten emitted.body

/-- These are the actual first three op nodes: allocate, deliver, return factory workspace. -/
def preparation : SysProg := QParamSys.Parser.spine (spine.take 3)

/-- The first observed ops are proved below to be exactly the first three structural op nodes. -/
def preparationOps : List SysOp := (QParamSys.Parser.opsOf emitted.body).take 3

def witness : QecPreparationWitness code qecEnv env source preparationOps
    sourceStart operationStart :=
  (read code qecEnv env source preparationOps sourceStart operationStart).get (by decide +kernel)

def timing : SysParams := (HeaderTiming.read emitted.header).get (by decide +kernel)

/-- A local run of only the three preparation operations, with seven explicit input data qubits. -/
def preparationLedger : Lifetimes.Ledger :=
  (Lifetimes.run timing env preparationOps
    (Lifetimes.initial (VerifiedResources.dataInputs 7))).get (by decide +kernel)

private def beforeGuard : SysProg → Bool
  | .guard _ _ => false
  | _ => true

/-- An actual structural prefix; its retained calls and loops are expanded by Materialize. -/
def beforeCorrection : SysProg := QParamSys.Parser.spine (spine.takeWhile beforeGuard)

def prefixOps : List SysOp :=
  (Materialize.materialize 512 emitted.witness emitted.gadgets beforeCorrection).getD []

def guards : List (List RecordBand × SysProg) := spine.filterMap fun p ↦
  match p with
  | .guard records body => some (records, body)
  | _ => none

def correction : List RecordBand × SysProg := guards.headD ([], .skip)

/-- Structural operation observations visit loops once and do not resolve calls. -/
def idleNodes : List SysOp := (QParamSys.Parser.opsOf emitted.body).filter fun op ↦
  match op.kind with
  | .idleExtract _ _ => true
  | _ => false

-- The existing mutual normalizer is irreducible; use its proved equations before deciding.
macro "boundary_decide" : tactic => `(tactic|
  (simp only [preparationOps, preparation, prefixOps,
    beforeCorrection, correction, guards, spine]
   delta emitted
   simp only [QParamSys.Parser.flatten, QParamSys.Parser.seqNorm]
   decide +kernel))

theorem exact_initial_prefix :
    spine.take 3 = preparationOps.map SysProg.op ∧
    spine = preparationOps.map SysProg.op ++ spine.drop 3 ∧
    Lifetimes.flatten preparation = some preparationOps := by boundary_decide

theorem actual_read :
    read code qecEnv env source preparationOps sourceStart operationStart = some witness :=
  (Option.some_get _).symm

theorem actual_code_and_source : InjectionSource.target.codes = [code] ∧
    code.n = 7 ∧ code.k = 1 ∧ CodeInterpretation.checkCode code = true ∧
    witness.species = .tState ∧ witness.band = ⟨.lit 0, .lit 1⟩ ∧
    qecEnv.eval witness.count = 1 ∧ witness.sourceTail.length = 18 := by decide +kernel

theorem exact_source_split : source.spine = source.spine.take sourceStart ++
    sourcePair witness.species witness.count witness.band ++ witness.sourceTail :=
  source_split witness

theorem actual_indexed_pair :
    preparationOps[operationStart]? = some witness.allocation ∧
    preparationOps[operationStart + 1]? = some witness.delivery := indexed_operations witness

theorem full_ordered_port : witness.port = (List.range 7).map (fun i ↦ (.anc, i)) ∧
    Lifetimes.allocationKeys env witness.allocation = witness.port ∧
    Lifetimes.keysOf env 1 witness.delivery.qubits = witness.port ∧
    witness.port.Nodup ∧ witness.allocationCount.eval env = 7 := by decide +kernel

theorem exact_workspace : Lifetimes.workspaceKeys env witness.delivery =
    (List.range 14).map (fun i ↦ (.anc, 7 + i)) ∧
    List.Disjoint witness.port (Lifetimes.workspaceKeys env witness.delivery) := by
  constructor
  · decide +kernel
  · unfold List.Disjoint
    decide +kernel

theorem timing_read : HeaderTiming.read emitted.header = some timing := (Option.some_get _).symm

theorem timing_declared : VerifiedResources.timingMatchesHeader timing emitted.header = true :=
  HeaderTiming.read_sound timing_read

theorem actual_preparation_times : Time.toNs env witness.allocation.startAt = 0 ∧
    Time.toNs env witness.delivery.startAt = 3 ∧ timing.magicLatencyNs = 19 := by
  decide +kernel

theorem workspace_returned_output_retained : witness.systemTail.length = 1 ∧
    witness.systemTail.map (Lifetimes.releasedKeys env) =
      [Lifetimes.workspaceKeys env witness.delivery] ∧
    witness.systemTail.map (fun op ↦ Time.toNs env op.startAt) = [22] := by decide +kernel

theorem preparation_lifetime : Lifetimes.run timing env preparationOps
    (Lifetimes.initial (VerifiedResources.dataInputs 7)) = some preparationLedger :=
  (Option.some_get _).symm

theorem local_preparation_resources : preparationLedger.peak = 28 ∧
    preparationLedger.live.length = 14 ∧
    ∀ key ∈ witness.port, key ∈ preparationLedger.live.map Lifetimes.Lease.key := by
  decide +kernel

theorem prefix_materialized :
    Materialize.materialize 512 emitted.witness emitted.gadgets beforeCorrection =
      some prefixOps := by boundary_decide

theorem prefix_expansion :
    Materialize.Expands emitted.gadgets emitted.witness [] [] 0 beforeCorrection prefixOps :=
  (Materialize.materialize_sound prefix_materialized).2

theorem actual_prefix_count : prefixOps.length = InjectionSource.beforeGuardOperationCount ∧
    prefixOps.length = 552 := by boundary_decide

theorem original_file_refused :
    Materialize.materialize 512 emitted.witness emitted.gadgets emitted.body = none := by
  decide +kernel

theorem original_guard_retained : guards.length = 1 ∧
    correction.1 = [{ base := .lit 4, hi := .lit 5, reg := .c }] ∧
    (spine.dropWhile beforeGuard).head? = some (.guard correction.1 correction.2) := by
  boundary_decide

theorem correction_has_no_expansion (ops : List SysOp) :
    ¬ Materialize.Expands emitted.gadgets emitted.witness [] [] 0
      (.guard correction.1 correction.2) ops := Materialize.guard_not_expanded

theorem unsupported_idle_scopes : idleNodes.length = 4 ∧
    idleNodes.map (fun op ↦ Time.toNs env op.startAt) = [2780, 3239, 4770, 6283] ∧
    idleNodes.all (fun op ↦ !VerifiedResources.supported env op) = true ∧
    (prefixOps.filter fun op ↦ match op.kind with | .idleExtract _ _ => true | _ => false).length
      = 1 := by boundary_decide

theorem prefix_chronology_gap :
    (prefixOps[200]?.map fun op ↦ Time.toNs env op.startAt) = some 1410 ∧
    (prefixOps[201]?.map fun op ↦ Time.toNs env op.startAt) = some 375 := by boundary_decide

#verify_clean exact_initial_prefix
#verify_clean actual_read
#verify_clean actual_code_and_source
#verify_clean exact_source_split
#verify_clean actual_indexed_pair
#verify_clean full_ordered_port
#verify_clean exact_workspace
#verify_clean timing_read
#verify_clean timing_declared
#verify_clean actual_preparation_times
#verify_clean workspace_returned_output_retained
#verify_clean preparation_lifetime
#verify_clean local_preparation_resources
#verify_clean prefix_materialized
#verify_clean prefix_expansion
#verify_clean actual_prefix_count
#verify_clean original_file_refused
#verify_clean original_guard_retained
#verify_clean correction_has_no_expansion
#verify_clean unsupported_idle_scopes
#verify_clean prefix_chronology_gap

end FormalRV.Examples.CompilerExport.InjectionBoundaryCertificate
