import FormalRV.QParamSpecSys.Certificate.ProgramResourceBounds
import FormalRV.QParamSpecSys.Certificate.ScheduledResources

/-!
# Exact resource observations of an admitted text program

This module gives exact observations of an admitted text program. An external simulator supplies no
proof premise: the peak comes from the canonical lifetime ledger and completion (`completionNs`,
`completion_le_iff`) from every materialized operation. `Matches`, `ScheduledMatches` and
`ScheduledCertificate` relate observed values to a certificate (`matches_bounds`,
`matches_least_horizon`, `scheduled_matches_bounds`), and `durationFloor` and `openingFloor` give
retiming floors (`retiming_work_floor`, `retiming_duration_floor`, `retiming_opening_floor`). These
observations concern primitive execution; whole-call reservation horizons are separate.
-/

namespace FormalRV.QParamSpecSys.TextResourceAudit

open FormalRV.System.SysProg FormalRV.QParamSys.Parser

/-- The same authored contracts over the existing indexed scheduling certificate. This changes
only the admitted event order; no new lifetime, protocol, cost, or service checker is introduced. -/
structure ScheduledCertificate (machineFields specFields : List (String × Nat))
    (file : SysFile) where
  timing : SysParams
  supply : MachineContract.Supply
  factories : List VerifiedResources.FactoryFootprint
  budget : AuthoredResourceSpec.Budget
  machine : AuthoredResourceSpec.machineBinds machineFields file timing supply = true
  factorySpecs : ∀ factory ∈ factories,
    AuthoredResourceSpec.readFactory specFields factory.state = some factory
  budgetSpec : AuthoredResourceSpec.readBudget specFields = some budget
  execution : ScheduledResources.FileCertificate timing supply factories file
  accepted : budget.check execution.region = true

/-- Latest physical completion, including a timestamped zero-duration release; empty traces end
at 0. -/
def completionNs (timing : SysParams) (env : String → Nat) : List SysOp → Nat
  | [] => 0
  | op :: ops => max (op.startAt.toNs env + opHoldNsAt timing env op.kind)
      (completionNs timing env ops)

theorem completion_le_iff (timing : SysParams) (env : String → Nat)
    (ops : List SysOp) (finish : Nat) :
    completionNs timing env ops ≤ finish ↔
      ∀ window ∈ MachineContract.traceWindows timing env ops, window.2.1 ≤ finish := by
  induction ops with
  | nil => simp [completionNs, MachineContract.traceWindows]
  | cons op ops ih =>
    simpa [completionNs, MachineContract.traceWindows, max_le_iff] using
      and_congr Iff.rfl ih

/-- Concrete numbers independently checked against the same canonical certificate. -/
def Matches {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : ProgramResourceBounds.Certificate machineFields specFields file)
    (peak finish : Nat) : Prop :=
  certificate.execution.region.ledger.peak = peak ∧
    completionNs certificate.timing file.env certificate.execution.region.ops = finish

def ScheduledMatches {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : ScheduledCertificate machineFields specFields file)
    (peak finish : Nat) : Prop :=
  certificate.execution.region.ledger.peak = peak ∧
    completionNs certificate.timing file.env certificate.execution.region.ops = finish

instance {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : ScheduledCertificate machineFields specFields file)
    (peak finish : Nat) : Decidable (ScheduledMatches certificate peak finish) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem scheduled_matches_bounds {machineFields specFields : List (String × Nat)} {file : SysFile}
    {certificate : ScheduledCertificate machineFields specFields file}
    {peak finish : Nat} (observed : ScheduledMatches certificate peak finish) :
    peak ≤ certificate.budget.qubits ∧ finish ≤ certificate.budget.runtimeNs ∧
      peak ≤ certificate.supply.qubits := by
  obtain ⟨hq, ht⟩ := certificate.budget.sound certificate.execution.region certificate.accepted
  have hm := MachineContract.check_qubit_bound _ _ _ _ _ certificate.execution.region.capacity
  have hc := (completion_le_iff _ _ _ _).mpr ht
  exact ⟨observed.1 ▸ hq, observed.2 ▸ hc, observed.1 ▸ hm⟩

instance {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : ProgramResourceBounds.Certificate machineFields specFields file)
    (peak finish : Nat) : Decidable (Matches certificate peak finish) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Every reported observation obeys both the authored budget and physical qubit capacity. -/
theorem matches_bounds {machineFields specFields : List (String × Nat)} {file : SysFile}
    {certificate : ProgramResourceBounds.Certificate machineFields specFields file}
    {peak finish : Nat} (observed : Matches certificate peak finish) :
    peak ≤ certificate.budget.qubits ∧ finish ≤ certificate.budget.runtimeNs ∧
      peak ≤ certificate.supply.qubits := by
  obtain ⟨hq, ht⟩ := ProgramResourceBounds.upper_bounds certificate
  have hm := MachineContract.check_qubit_bound _ _ _ _ _ certificate.execution.region.capacity
  have hc := (completion_le_iff _ _ _ _).mpr ht
  exact ⟨observed.1 ▸ hq, observed.2 ▸ hc, observed.1 ▸ hm⟩

/-- The reported completion is the least horizon containing every primitive window. -/
theorem matches_least_horizon {machineFields specFields : List (String × Nat)} {file : SysFile}
    {certificate : ProgramResourceBounds.Certificate machineFields specFields file}
    {peak finish : Nat} (observed : Matches certificate peak finish) (horizon : Nat) :
    finish ≤ horizon ↔
      ∀ window ∈ MachineContract.traceWindows certificate.timing file.env
        certificate.execution.region.ops, window.2.1 ≤ horizon := by
  rw [← observed.2]
  exact completion_le_iff _ _ _ _

/-- Machine service work yields a schedule-independent floor for every independently admitted
retiming of these instructions. The simulator's chosen schedule is not assumed optimal. -/
theorem retiming_work_floor {machineFields specFields : List (String × Nat)} {file : SysFile}
    (certificate : ProgramResourceBounds.Certificate machineFields specFields file)
    {dataWidth : Nat} {program : SysProg}
    (candidate : VerifiedResources.Certificate certificate.timing file.env certificate.supply
      certificate.factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions certificate.execution.region.ops candidate.ops)
    (axis : MachineContract.Axis) :
    ProgramResourceBounds.work certificate.timing file.env certificate.factories axis
      certificate.execution.region.ops ≤ MachineContract.capacity certificate.supply axis *
        completionNs certificate.timing file.env candidate.ops :=
  ProgramResourceBounds.every_schedule_work_floor _ candidate same axis _
    ((completion_le_iff _ _ _ _).mp (Nat.le_refl _))

/-- Largest primitive latency, independent of start times and of instruction order. -/
def durationFloor (timing : SysParams) (env : String → Nat) : List SysOp → Nat
  | [] => 0
  | op :: ops => max (opHoldNsAt timing env op.kind) (durationFloor timing env ops)

theorem durationFloor_le {timing : SysParams} {env : String → Nat} {ops : List SysOp}
    {finish : Nat} (holds : ∀ op ∈ ops, opHoldNsAt timing env op.kind ≤ finish) :
    durationFloor timing env ops ≤ finish := by
  induction ops with
  | nil => exact Nat.zero_le _
  | cons op ops ih =>
    exact max_le (holds op (by simp)) (ih (fun x hx ↦ holds x (by simp [hx])))

/-- This floor holds for every retiming, including a larger class than admitted schedules. -/
theorem retiming_duration_floor {timing : SysParams} {env : String → Nat}
    {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate) :
    durationFloor timing env original ≤ completionNs timing env candidate := by
  apply durationFloor_le
  intro op member
  exact ProgramResourceBounds.every_schedule_operation_floor same _
    ((completion_le_iff _ _ _ _).mp (Nat.le_refl _)) op member

/-- Every allocation/workspace request needs its entire batch simultaneously. -/
def openingFloor (env : String → Nat) : List SysOp → Nat
  | [] => 0
  | op :: ops => max (Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op).length
      (openingFloor env ops)

theorem openingFloor_le_peak {timing : SysParams} {env : String → Nat}
    {ops : List SysOp} {initial final : Lifetimes.Ledger}
    (run : Lifetimes.run timing env ops initial = some final) :
    openingFloor env ops ≤ final.peak := by
  induction ops generalizing initial with
  | nil => exact Nat.zero_le _
  | cons op ops ih =>
    simp only [Lifetimes.run] at run
    cases hs : Lifetimes.step timing env initial op with
    | none => simp [hs] at run
    | some next =>
      simp only [hs, Option.bind_some] at run
      apply max_le _ (ih run)
      have sizes := congrArg List.length
        (Lifetimes.advance_live_keys timing env initial op)
      rw [← Lifetimes.step_eq_advance hs] at sizes
      simp only [List.length_map, List.length_append] at sizes
      have hbatch : (Lifetimes.allocationKeys env op ++
          Lifetimes.workspaceKeys env op).length ≤ next.live.length := by
        simp only [List.length_append]
        omega
      exact hbatch.trans ((Lifetimes.step_live_le_peak hs).trans (Lifetimes.run_peak_mono run))

theorem openingFloor_retiming {env : String → Nat} {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate) :
    openingFloor env original = openingFloor env candidate := by
  have hm := same.map (fun op ↦
    (Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op).length)
  have fold : ∀ ops : List SysOp, openingFloor env ops =
      ((ops.map fun op ↦
        (Lifetimes.allocationKeys env op ++ Lifetimes.workspaceKeys env op).length).foldr max
          0) := by
    intro ops
    induction ops with
    | nil => rfl
    | cons op ops ih => simpa [openingFloor] using congrArg (max _) ih
  simp only [List.map_map, Lifetimes.allocationKeys, Lifetimes.workspaceKeys] at hm
  rw [fold original, fold candidate]
  exact (List.Perm.foldr_op_eq (op := max) hm).symm

/-- A nonzero qubit floor for ancilla-only programs, not just the initial data width. -/
theorem retiming_opening_floor {timing : SysParams} {env : String → Nat}
    {supply : MachineContract.Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg} {original : List SysOp}
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions original candidate.ops) :
    openingFloor env original ≤ candidate.ledger.peak := by
  rw [openingFloor_retiming same]
  exact openingFloor_le_peak candidate.lifetime

#verify_clean completion_le_iff
#verify_clean scheduled_matches_bounds
#verify_clean matches_bounds
#verify_clean matches_least_horizon
#verify_clean retiming_work_floor
#verify_clean retiming_duration_floor
#verify_clean openingFloor_le_peak
#verify_clean openingFloor_retiming
#verify_clean retiming_opening_floor

end FormalRV.QParamSpecSys.TextResourceAudit
