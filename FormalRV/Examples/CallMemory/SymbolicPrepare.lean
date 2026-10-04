import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Commands.ResourceCertificateCommand
import FormalRV.QParamSpecSys.Materialize.MaterializeLoopComposition
import FormalRV.QParamSpecSys.Services.GadgetServiceSpec
import FormalRV.QParamSpecSys.SourceChecks.SourceCompletion

/-! One indexed preparation proof, reused for every natural loop size. The full machine check
comes from nonoverlapping opaque service reservations, rather than expanded trace evaluation.
-/
namespace FormalRV.Examples.CallMemory.SymbolicPrepare
open FormalRV.System.SysProg FormalRV.QParamSpecSys
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

sys_def program from "FormalRV/Examples/CallMemory/symbolic_prepare.sysprog"
sys_contract_fields machineFields "machine" from "FormalRV/Examples/CallMemory/symbolic_prepare.sysprog"
sys_contract_fields specFields "spec" from "FormalRV/Examples/CallMemory/symbolic_prepare.sysprog"

def timing := (HeaderTiming.read program.header).get (by decide +kernel)
def supply := (MachineContract.supplyOf machineFields).toOption.get (by decide +kernel)
@[simp] theorem reset_time : timing.resetNs = 1000 := by decide +kernel
@[simp] theorem gate_time : timing.gate1qNs = 100 := by decide +kernel
def operation (kind : SysOpKind) (i t : Nat) : SysOp :=
  {kind := kind, qubits := [⟨.anc, .lit i, none, none⟩], startAt := ⟨.lit t, .ns⟩}
def body (i : Nat) : List SysOp :=
  [operation (.requestAncilla (.lit 1)) i (i * 1100),
    operation (.gate1q 0) i (i * 1100 + 1000),
    operation (.releaseAncilla (.lit 1)) i (i * 1100 + 1100)]
def memory (i : Nat) : Lifetimes.Ledger := ⟨[], min i 1, i * 1100⟩
def protocol (i : Nat) : Protocol.State := ⟨[], [], i * 1100⟩

theorem local_memory (env : String → Nat) (i : Nat) :
    Lifetimes.run timing env (body i) (memory i) = some (memory (i + 1)) := by
  simp [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
    Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
    Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, body, operation, memory,
    Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs]
  omega

theorem local_protocol (env : String → Nat) (i : Nat) :
    Protocol.run timing env (body i) (protocol i) = some (protocol (i + 1)) := by
  simp [Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK, Protocol.recordsOK,
    Protocol.bandsValid, Protocol.recordKeys, Protocol.advance, body, operation, protocol,
    Time.toNs, nexpr_eval]
  omega

def reservation (i : Nat) : GadgetServices.Reservation :=
  ⟨i * 1100, (i + 1) * 1100, ⟨1, 0, 0, 0, 0, 1⟩⟩

theorem local_services (env : String → Nat) (i : Nat) :
    GadgetServices.check timing env (VerifiedResources.factoryDemand [])
      (reservation i) (body i) = true := by
  simp [GadgetServices.check, reservation, body, operation, MachineContract.traceWindows,
    Laws.peakSpec, Laws.loadAt, Laws.covers, MachineContract.Axis.all,
    MachineContract.weight, MachineContract.ratePerUs, MachineContract.preparedQubits,
    VerifiedResources.factoryDemand, GadgetServices.Profile.capacity, wGate, wMagicAt, wMagic,
    wDecodeAt, bandBits, opHoldNsAt, opHoldNs, Time.toNs,
    nexpr_eval]
  omega

def group (env : String → Nat) (i : Nat) :
    GadgetServices.CertifiedGroup timing env (VerifiedResources.factoryDemand []) :=
  ⟨reservation i, body i, local_services env i⟩

def callee (env : String → Nat) (i : Nat) :
    ExecutionComposition.Certificate timing env (body i) (memory i) (protocol i) 1 :=
  ⟨memory (i + 1), protocol (i + 1), local_memory env i, local_protocol env i,
    Nat.min_le_right _ _⟩

def trace (n : Nat) : List SysOp := (List.range n).flatMap body

theorem static_checks (env : String → Nat) (i : Nat) :
    (body i).all (VerifiedResources.supported env) = true ∧
    (body i).all (VerifiedResources.factoryFits timing env []) = true ∧
    (body i).all (MachineContract.timed timing env) = true := by
  simp [body, operation, VerifiedResources.supported, VerifiedResources.factoryFits,
    Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, MachineContract.timed,
    opHoldNsAt, opHoldNs, nexpr_eval]

theorem resources (env : String → Nat) (n : Nat) :
    ∃ result : VerifiedResources.Certificate timing env supply [] 0 (Materialize.asProgram (trace n)),
      result.ledger = memory n ∧ result.ledger.peak ≤ 1 := by
  apply IterationResources.verified (group env) memory protocol n rfl rfl (by decide +kernel)
    (fun i _ ↦ callee env i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro i j hij _
    change (i + 1) * 1100 ≤ j * 1100
    omega
  · intro i _ axis
    change (⟨1, 0, 0, 0, 0, 1⟩ : GadgetServices.Profile).capacity axis ≤
      MachineContract.capacity supply axis
    cases axis <;> decide +kernel
  · decide +kernel
  · exact fun i _ ↦ (static_checks env i).1
  · exact fun i _ ↦ (static_checks env i).2.1
  · exact fun i _ ↦ (static_checks env i).2.2
  · rfl
  · rfl

theorem upper_time (env : String → Nat) (n : Nat) :
    TextResourceAudit.completionNs timing env (trace n) ≤ n * 1100 := by
  apply IterationResources.completion (group env) n (n * 1100)
  intro i hi
  change (i + 1) * 1100 ≤ n * 1100
  omega

theorem work_per_trip (env : String → Nat) (i : Nat) :
    ProgramResourceBounds.work timing env [] .ancilla (body i) = 1000 := by
  simp [ProgramResourceBounds.work, body, operation, MachineContract.weight,
    MachineContract.preparedQubits, MachineContract.ratePerUs, VerifiedResources.factoryDemand,
    opHoldNsAt, opHoldNs, nexpr_eval]

theorem work_all_trips (env : String → Nat) (n : Nat) :
    ProgramResourceBounds.work timing env [] .ancilla (trace n) = n * 1000 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have last := work_per_trip env n
    simpa [trace, List.range_succ, ProgramResourceBounds.work, List.sum_append, Nat.add_mul]
      using congrArg₂ (· + ·) ih last

theorem lower_time (env : String → Nat) (n : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply [] 0 p)
    (same : ProgramResourceBounds.SameInstructions (trace n) candidate.ops) :
    n * 1000 ≤ TextResourceAudit.completionNs timing env candidate.ops := by
  have bound := ProgramResourceBounds.every_schedule_work_floor (trace n) candidate same .ancilla
    _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work_all_trips] at bound
  change n * 1000 ≤ 1 * TextResourceAudit.completionNs timing env candidate.ops at bound
  simpa using bound

theorem hundred_thousand_calls :
    ∃ result : VerifiedResources.Certificate timing (fun _ ↦ 0) supply [] 0
      (Materialize.asProgram (trace 100000)), result.ledger.peak ≤ 1 := by
  obtain ⟨result, _, bound⟩ := resources (fun _ ↦ 0) 100000
  exact ⟨result, bound⟩

def template (kind : SysOpKind) (t : Nat) : SysOp :=
  {kind := kind, qubits := [⟨.anc, .var "base", none, none⟩], startAt := ⟨.lit t, .ns⟩}
def prepare : SysGadget :=
  ⟨"prepare", ["base"], ⟨.lit 1100, .ns⟩,
    .seq (.op (template (.requestAncilla (.lit 1)) 0))
      (.seq (.op (template (.gate1q 0) 1000))
        (.op (template (.releaseAncilla (.lit 1)) 1100))),
    some {ancilla := .add (.var "base") (.lit 1)}⟩

theorem gadgets_from_text : program.gadgets = [prepare] := by decide +kernel
theorem loop_from_text : program.body =
    .forRange "i" (.lit 0) (.var "n") ⟨.lit 1100, .ns⟩
      (.call "prepare" [.var "i"] ⟨.lit 0, .ns⟩) := by decide +kernel

theorem trip_materialized (n i : Nat) :
    Materialize.expand [prepare] [("n", n)] 6 [("i", i)] [] (i * 1100)
      (.call "prepare" [.var "i"] ⟨.lit 0, .ns⟩) = some (body i) := by
  rfl

theorem materialized (n : Nat) :
    Materialize.materialize 7 [("n", n)] program.gadgets program.body = some (trace n) := by
  rw [gadgets_from_text, loop_from_text]
  have declared : Materialize.declarationsOK [("n", n)] [prepare] = true := by
    simp [Materialize.declarationsOK, Materialize.uniqueNames, prepare]
    decide +kernel
  simp only [Materialize.materialize, declared, ↓reduceIte]
  apply Materialize.expand_loop_of_trips
  · rfl
  · intro i _
    simpa [Materialize.envOf, nexpr_eval, Time.toNs] using
      trip_materialized n i

theorem source_expands (n : Nat) :
    Materialize.Expands program.gadgets [("n", n)] [] [] 0 program.body (trace n) :=
  (Materialize.materialize_sound (materialized n)).2

def point (n : Nat) : FormalRV.QParamSys.Parser.SysFile :=
  {program with witness := [("n", n)]}
def totals : Totals := {ancilla := .var "n"}

theorem gadget_profile : GadgetServiceSpec.readProfile specFields "prepare" =
    some ⟨1, 0, 0, 0, 0, 1⟩ := by decide +kernel
theorem gadget_budget : AuthoredResourceSpec.readBudget specFields "prepare_" =
    some ⟨1, 1100⟩ := by decide +kernel

def authored_group (env : String → Nat) (i : Nat) :
    GadgetServiceSpec.AuthoredGroup timing env (VerifiedResources.factoryDemand [])
      specFields "prepare" (i * 1100) ((i + 1) * 1100) (body i) :=
  ⟨group env i, gadget_profile, rfl, rfl, rfl⟩

theorem widths_from_text : program.totals = some totals := by decide +kernel

theorem declared_bounds (n : Nat) :
    (trace n).all (VerifiedResources.withinDeclarations (point n).env totals) = true := by
  apply IterationResources.all_trips
  intro i hi
  simpa [body, operation, VerifiedResources.withinDeclarations, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.releasedKeys, Lifetimes.keysOf,
    Lifetimes.siteKeys, siteKeysAt, Protocol.recordKeys, totals, point,
    FormalRV.QParamSys.Parser.SysFile.env, nexpr_eval] using hi

/-- The actual parsed source, machine, widths and authored program budget hold at every witness
up to 100000. No interpreter is run over the expanded list to construct this certificate. -/
theorem file_certificate (n : Nat) (withinBudget : n ≤ 100000) :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point n)) := by
  obtain ⟨region, memoryEnd, peak⟩ := resources (point n).env n
  have exactOps : region.ops = trace n := by
    have h := region.exactTrace
    rw [Materialize.flatten_asProgram] at h
    exact (Option.some.inj h).symm
  let execution : StructuredResources.FileCertificate timing supply [] (point n) := {
    totals := totals
    declared := widths_from_text
    parameterPoint := by rfl
    widthsClosed := by rfl
    timingDeclared := by change VerifiedResources.timingMatchesHeader timing program.header = true
                         decide +kernel
    fuel := 7
    ops := trace n
    materialized := materialized n
    region := region
    bounds := declared_bounds n }
  refine ⟨{
    timing := timing
    supply := supply
    factories := []
    budget := ⟨1, 110000000⟩
    machine := ?_
    factorySpecs := by simp
    budgetSpec := by decide +kernel
    execution := execution
    accepted := ?_ }⟩
  · change AuthoredResourceSpec.machineBinds machineFields program timing supply = true
    decide +kernel
  · change (AuthoredResourceSpec.Budget.mk 1 110000000).check region = true
    simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, exactOps]
    refine ⟨peak, ?_⟩
    apply (TextResourceAudit.completion_le_iff _ _ _ _).mp
    exact (upper_time (point n).env n).trans (by omega)

theorem actual_file_hundred_thousand :
    Nonempty (ProgramResourceBounds.Certificate machineFields specFields (point 100000)) :=
  file_certificate 100000 (Nat.le_refl _)

theorem source_completion_checked (n : Nat) :
    SourceCompletion.check timing program.gadgets [("n", n)] specFields 7 [] [] 0
      program.body (n * 1100) = true := by
  rw [gadgets_from_text, loop_from_text]
  simp [SourceCompletion.check, gadget_budget, prepare, template, SourceCompletion.arguments,
    SourceCompletion.start, SourceCompletion.span, SourceCompletion.opEnd,
    Materialize.opClosed, Materialize.opExprs, Materialize.kindExprs, Materialize.siteExprs,
    Materialize.exprClosed, Materialize.bound, Materialize.envOf,
    Materialize.instantiateOp, Materialize.literalBindings, substOp, substIdx,
    Time.toNs, nexpr_eval, opHoldNsAt, opHoldNs, List.all_eq_true]
  intro i hi
  omega

def source_completion (n : Nat) :
    SourceCompletion.Certificate timing specFields (point n) (n * 1100) :=
  ⟨7, source_completion_checked n⟩

theorem exact_time (env : String → Nat) (n : Nat) :
    TextResourceAudit.completionNs timing env (trace n) = n * 1100 := by
  apply Nat.le_antisymm (upper_time env n)
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have member : operation (.releaseAncilla (.lit 1)) n (n * 1100 + 1100) ∈ trace (n + 1) :=
      List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), by simp [body]⟩
    have bound := (TextResourceAudit.completion_le_iff timing env (trace (n + 1)) _).mp
      (Nat.le_refl _) _ (List.mem_map.mpr ⟨_, member, rfl⟩)
    simpa [operation, Time.toNs, opHoldNsAt, opHoldNs,
      nexpr_eval, Nat.add_mul] using bound

theorem lower_qubits (env : String → Nat) (n : Nat) (nonempty : 0 < n) {p : SysProg}
    (candidate : VerifiedResources.Certificate timing env supply [] 0 p)
    (same : ProgramResourceBounds.SameInstructions (trace n) candidate.ops) :
    1 ≤ candidate.ledger.peak := by
  have floor := TextResourceAudit.retiming_opening_floor candidate same
  apply Nat.le_trans _ floor
  cases n with
  | zero => omega
  | succ n =>
    rw [trace, List.range_succ_eq_map, List.flatMap_cons]
    change 1 ≤ max 1 _
    exact Nat.le_max_left _ _

#verify_clean local_memory
#verify_clean local_protocol
#verify_clean local_services
#verify_clean callee
#verify_clean static_checks
#verify_clean resources
#verify_clean upper_time
#verify_clean work_all_trips
#verify_clean lower_time
#verify_clean hundred_thousand_calls
#verify_clean gadgets_from_text
#verify_clean loop_from_text
#verify_clean trip_materialized
#verify_clean materialized
#verify_clean source_expands
#verify_clean declared_bounds
#verify_clean file_certificate
#verify_clean actual_file_hundred_thousand
#verify_clean gadget_profile
#verify_clean gadget_budget
#verify_clean authored_group
#verify_clean source_completion
#verify_clean exact_time
#verify_clean lower_qubits
end FormalRV.Examples.CallMemory.SymbolicPrepare
