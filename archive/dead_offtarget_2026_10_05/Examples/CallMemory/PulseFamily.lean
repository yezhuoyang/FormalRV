import FormalRV.QParamSpecSys.CallContracts.SingleGateCall
import FormalRV.QParamSpecSys.SourceAssembly.SourceLoopAssembly
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Materialize.MaterializeLoopComposition
import FormalRV.QParamSpecSys.Materialize.MaterializeDeterminism
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand

/-! An unbounded work/time family over the actual text: n opaque pulse calls beginning at
epoch. Local source, storage and service proofs are reused uniformly; physical execution uses
the existing iteration rule. No full-trace checker is evaluated to prove the universal result.
The full opaque VM bundle below is additionally checked for the concrete file witness.
-/
namespace FormalRV.Examples.CallMemory.PulseFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open Materialize SourceServices
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

sys_certify_scheduled_resources from "FormalRV/Examples/CallMemory/pulse_family.sysprog"

@[simp] theorem gate_time : timing.gate1qNs = 100 := by decide +kernel

def point (n epoch : Nat) : FormalRV.QParamSys.Parser.SysFile :=
  {program with witness := [("n", n), ("epoch", epoch)]}

def context (n epoch : Nat) : SingleGateCall.Context where
  timing := timing
  globals := (point n epoch).witness
  gadgets := program.gadgets
  fields := specFields
  factories := []
  name := "pulse"
  formal := "base"
  span := 100
  positive := by decide +kernel
  durationFits := by decide +kernel
  found := by decide +kernel
  namedProfile := by decide +kernel
  namedBudget := by decide +kernel
  namedReturn := by decide +kernel

def call : SysProg := .call "pulse" [.lit 0] ⟨.var "epoch", .ns⟩

theorem loop_from_text : program.body =
    .forRange "i" (.lit 0) (.var "n") ⟨.lit 100, .ns⟩ call := by decide +kernel

def trip (n epoch j : Nat) :
    SourceServices.Block timing program.gadgets (point n epoch).witness specFields
      (VerifiedResources.factoryDemand []) [("i", j)] [] (j * 100) call :=
  SingleGateCall.instantiate (context n epoch) 0 [("i", j)] [] (j * 100) [.lit 0]
    ⟨.var "epoch", .ns⟩ (by rfl) (by rfl) (by rfl)

/-- Total assembly: the same body proof supplies every loop size and call epoch. -/
def block (n epoch : Nat) :
    SourceServices.Block timing program.gadgets (point n epoch).witness specFields
      (VerifiedResources.factoryDemand []) [] [] 0 program.body := by
  rw [loop_from_text]
  refine SourceLoopAssembly.assemble (by rfl) ?_
  intro j
  simpa only [nexpr_eval, Time.toNs, Nat.zero_add] using trip n epoch j

def body (epoch i : Nat) : List SysOp := [SingleGateCall.operation 0 (i * 100 + epoch)]
def trace (n epoch : Nat) : List SysOp := (List.range n).flatMap (body epoch)

theorem gadgets_from_text : program.gadgets = [SingleGateCall.gadget "pulse" "base" 100] := by
  decide +kernel

theorem trip_materialized (n epoch i : Nat) :
    Materialize.expand program.gadgets (point n epoch).witness 3 [("i", i)] [] (i * 100)
      call = some (body epoch i) := by
  rw [gadgets_from_text]
  rfl

theorem materialized_family (n epoch : Nat) :
    Materialize.materialize 4 (point n epoch).witness program.gadgets program.body =
      some (trace n epoch) := by
  have declared : Materialize.declarationsOK (point n epoch).witness program.gadgets = true := by
    rw [gadgets_from_text]
    rfl
  simp only [Materialize.materialize, declared, ↓reduceIte, loop_from_text]
  apply Materialize.expand_loop_of_trips
  · rfl
  · intro i _
    simpa only [nexpr_eval, Time.toNs, Nat.zero_add] using trip_materialized n epoch i

theorem exact_body (n epoch : Nat) :
    (block n epoch).groups.flatMap GadgetServices.CertifiedGroup.ops = trace n epoch :=
  Materialize.expands_unique (block n epoch).layout.expands
    (Materialize.materialize_sound (materialized_family n epoch)).2

def memory (epoch : Nat) : Nat → Lifetimes.Ledger
  | 0 => Lifetimes.initial [(.data, 0)]
  | i + 1 => SingleGateCall.output (context 0 epoch) 0 (i * 100 + epoch)

def protocol (epoch : Nat) : Nat → Protocol.State
  | 0 => Protocol.initial []
  | i + 1 => ⟨[], [], i * 100 + epoch⟩

theorem local_memory (env : String → Nat) (epoch i : Nat) :
    Lifetimes.run timing env (body epoch i) (memory epoch i) =
      some (memory epoch (i + 1)) := by
  cases i <;>
    simp [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
      Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
      body, SingleGateCall.operation, SingleGateCall.output, context, memory,
      Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs, Nat.add_mul] <;> omega

theorem local_protocol (env : String → Nat) (epoch i : Nat) :
    Protocol.run timing env (body epoch i) (protocol epoch i) =
      some (protocol epoch (i + 1)) := by
  cases i <;>
    simp [Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK,
      Protocol.recordsOK, Protocol.bandsValid, Protocol.recordKeys, Protocol.advance,
      Protocol.initial, body, SingleGateCall.operation, protocol, Time.toNs, nexpr_eval,
      Nat.add_mul] <;> omega

def group (n epoch i : Nat) := SingleGateCall.primitive (context n epoch) 0 (i * 100 + epoch)

def callee (n epoch i : Nat) : ExecutionComposition.Certificate timing (point n epoch).env
    (body epoch i) (memory epoch i) (protocol epoch i) 1 :=
  ⟨memory epoch (i + 1), protocol epoch (i + 1), local_memory _ epoch i,
    local_protocol _ epoch i, Nat.le_refl _⟩

theorem resources (n epoch : Nat) :
    ∃ result : VerifiedResources.Certificate timing (point n epoch).env supply [] 1
      (Materialize.asProgram (trace n epoch)), result.ledger.peak ≤ 1 := by
  suffices full : ∃ result : VerifiedResources.Certificate timing (point n epoch).env supply [] 1
      (Materialize.asProgram (trace n epoch)),
      result.ledger = memory epoch n ∧ result.ledger.peak ≤ 1 by
    obtain ⟨result, _, peak⟩ := full
    exact ⟨result, peak⟩
  apply IterationResources.verified (group n epoch)
    (memory epoch) (protocol epoch) n rfl rfl (Nat.le_refl 1)
    (fun i _ ↦ callee n epoch i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro i j hij _
    change i * 100 + epoch + 100 ≤ j * 100 + epoch
    omega
  · intro i _ axis
    change SingleGateCall.profile.capacity axis ≤ MachineContract.capacity supply axis
    cases axis <;> decide +kernel
  · decide +kernel
  · intro i _
    rfl
  · intro i _
    rfl
  · intro i _
    rfl
  · cases n <;> rfl
  · cases n <;> rfl

theorem completion_family (n epoch : Nat) :
    TextResourceAudit.completionNs timing (point n epoch).env (trace n epoch) ≤
      n * 100 + epoch := by
  apply IterationResources.completion (group n epoch) n (n * 100 + epoch)
  intro i hi
  change i * 100 + epoch + 100 ≤ n * 100 + epoch
  omega

theorem exact_completion (n epoch : Nat) (nonempty : 0 < n) :
    TextResourceAudit.completionNs timing (point n epoch).env (trace n epoch) =
      n * 100 + epoch := by
  apply Nat.le_antisymm (completion_family n epoch)
  cases n with
  | zero => omega
  | succ n =>
    have member : SingleGateCall.operation 0 (n * 100 + epoch) ∈ trace (n + 1) epoch :=
      List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), by simp [body]⟩
    have bound := (TextResourceAudit.completion_le_iff timing (point (n + 1) epoch).env
      (trace (n + 1) epoch) _).mp (Nat.le_refl _) _ (List.mem_map.mpr ⟨_, member, rfl⟩)
    simpa [SingleGateCall.operation, Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs,
      Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using bound

/-- A large instantiation applies the indexed theorem instead of reducing a million operations. -/
theorem million_calls :
    ∃ result : VerifiedResources.Certificate timing (point 1000000 700).env supply [] 1
      (Materialize.asProgram (trace 1000000 700)), result.ledger.peak ≤ 1 := resources _ _

/-- The source assembler and physical trace agree at the same large parameter point. -/
theorem million_source :
    (block 1000000 700).groups.flatMap GadgetServices.CertifiedGroup.ops = trace 1000000 700 :=
  exact_body _ _

/-- The universally constructed execution also discharges the actual machine and program
budget. This is the physical file certificate; opaque source blocks are supplied by `block`. -/
theorem file_family (n epoch : Nat) (budgetFits : n * 100 + epoch ≤ 1000000000) :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point n epoch)) := by
  obtain ⟨region, peak⟩ := resources n epoch
  have exactOps : region.ops = trace n epoch := by
    have h := region.exactTrace
    rw [Materialize.flatten_asProgram] at h
    exact (Option.some.inj h).symm
  let widths : Totals := {data := .lit 1}
  have declared : (point n epoch).totals = some widths := by rfl
  have inBounds : (trace n epoch).all
      (VerifiedResources.withinDeclarations (point n epoch).env widths) = true := by
    apply IterationResources.all_trips
    intro i _
    rfl
  let execution : StructuredResources.FileCertificate timing supply [] (point n epoch) := {
    totals := widths
    declared := declared
    parameterPoint := by rfl
    widthsClosed := by rfl
    timingDeclared := by
      change VerifiedResources.timingMatchesHeader timing program.header = true
      decide +kernel
    fuel := 4
    ops := trace n epoch
    materialized := materialized_family n epoch
    region := region
    bounds := inBounds }
  refine ⟨{
    timing := timing
    supply := supply
    factories := []
    budget := ⟨1, 1000000000⟩
    machine := ?_
    factorySpecs := by simp
    budgetSpec := by decide +kernel
    execution := execution
    accepted := ?_ }⟩
  · change AuthoredResourceSpec.machineBinds machineFields program timing supply = true
    decide +kernel
  · change (AuthoredResourceSpec.Budget.mk 1 1000000000).check region = true
    simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, exactOps]
    refine ⟨peak, ?_⟩
    exact (TextResourceAudit.completion_le_iff _ _ _ _).mp
      ((completion_family n epoch).trans budgetFits)

theorem million_file :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point 1000000 700)) :=
  file_family _ _ (by decide +kernel)

theorem work_family (n epoch : Nat) :
    ProgramResourceBounds.work timing (point n epoch).env [] .gates (trace n epoch) =
      n * 100 := by
  simp [ProgramResourceBounds.work, trace, body, SingleGateCall.operation,
    MachineContract.weight, wGate, opHoldNsAt, opHoldNs,
    VerifiedResources.factoryDemand, List.map_flatMap]
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [List.range_succ, List.flatMap_append, List.sum_append, Nat.add_mul] using ih

/-- A new timestamp assignment cannot avoid the total one-slot gate work. -/
theorem every_schedule_lower (n epoch : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing (point n epoch).env supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions (trace n epoch) candidate.ops) :
    n * 100 ≤ TextResourceAudit.completionNs timing (point n epoch).env candidate.ops := by
  have floor := ProgramResourceBounds.every_schedule_work_floor (trace n epoch) candidate same
    .gates _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work_family] at floor
  change n * 100 ≤ 1 * _ at floor
  simpa using floor

theorem every_schedule_qubits (n epoch : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing (point n epoch).env supply [] 1 p) :
    1 ≤ candidate.ledger.peak := ProgramResourceBounds.data_qubit_floor candidate

#verify_clean block
#verify_clean exact_body
#verify_clean local_memory
#verify_clean local_protocol
#verify_clean resources
#verify_clean completion_family
#verify_clean exact_completion
#verify_clean million_calls
#verify_clean million_source
#verify_clean file_family
#verify_clean million_file
#verify_clean work_family
#verify_clean every_schedule_lower
#verify_clean every_schedule_qubits
end FormalRV.Examples.CallMemory.PulseFamily
