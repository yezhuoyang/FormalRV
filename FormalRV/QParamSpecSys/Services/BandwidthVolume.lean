import FormalRV.QParamSpecSys.Services.AncillaBandwidth

/-! One work/volume argument for classical traffic, routed qubits, and ancilla preparation. -/
namespace FormalRV.QParamSpecSys.MachineContract
open FormalRV.System.SysProg
set_option autoImplicit false

/-- Explicit service volume; the three slot-count axes carry no transfer units. -/
def transferUnits (env : String → Nat) (axis : Axis) (op : SysOp) : Nat :=
  match axis with
  | .classical => bandBits env op.reads + bandBits env op.writes
  | .routing => match op.kind with
    | .route => (op.qubits.map (siteWidth env)).sum
    | _ => 0
  | .ancilla => preparedQubits env op
  | _ => 0

/-- Request size, not the number of system calls, determines reserved bandwidth. -/
theorem transfer_rate_le_weight (timing : SysParams) (env : String → Nat)
    (axis : Axis) (op : SysOp) (extra : Axis → SysOp → Nat)
    (positive : 0 < opHoldNsAt timing env op.kind) :
    ratePerUs (transferUnits env axis op) (opHoldNsAt timing env op.kind) ≤
      weight timing env axis op extra := by
  cases axis with
  | gates | factories | decoders =>
      simp only [transferUnits, weight, ratePerUs_zero _ positive]
      exact Nat.zero_le _
  | ancilla => exact Nat.le_add_right _ _
  | routing =>
      cases kind : op.kind <;> simp only [transferUnits, weight, kind]
      all_goals try { exact Nat.le_add_right _ _ }
      all_goals rw [ratePerUs_zero _ (by simpa only [kind] using positive)]
      all_goals exact Nat.zero_le _
  | classical =>
      cases kind : op.kind <;> simp only [transferUnits, weight, kind]
      all_goals try { exact Nat.le_add_right _ _ }
      rename_i rounds inputNs
      have longer : max 1 (inputNs.eval env) ≤
          opHoldNsAt timing env (.decodeSyndromeInput rounds inputNs) := by
        simp only [kind, opHoldNsAt] at positive ⊢
        omega
      exact (ratePerUs_antitone_duration _ _ _ (by omega) longer).trans (Nat.le_add_right _ _)

/-- Timed admission excludes hiding positive traffic in a zero-duration release. -/
theorem zero_duration_transfer (timing : SysParams) (env : String → Nat)
    (axis : Axis) (op : SysOp) (accepted : timed timing env op = true)
    (zero : opHoldNsAt timing env op.kind = 0) : transferUnits env axis op = 0 := by
  cases kind : op.kind <;> simp_all [timed]
  cases axis <;> simp_all [transferUnits, preparedQubits, bandBits]

/-- Each explicit transfer is paid for in units times nanoseconds per microsecond. -/
theorem transfer_work_covered (timing : SysParams) (env : String → Nat)
    (axis : Axis) (op : SysOp) (extra : Axis → SysOp → Nat)
    (accepted : timed timing env op = true) :
    transferUnits env axis op * 1000 ≤
      weight timing env axis op extra * opHoldNsAt timing env op.kind := by
  by_cases positive : 0 < opHoldNsAt timing env op.kind
  · exact (ratePerUs_covers_work _ _ positive).trans (by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_right (opHoldNsAt timing env op.kind)
        (transfer_rate_le_weight timing env axis op extra positive))
  · have zero : opHoldNsAt timing env op.kind = 0 := by omega
    simp [zero_duration_transfer timing env axis op accepted zero]

theorem transfer_trace_work_covered (timing : SysParams) (env : String → Nat)
    (factories : List VerifiedResources.FactoryFootprint) (axis : Axis) (ops : List SysOp)
    (accepted : ops.all (timed timing env) = true) :
    (ops.map (transferUnits env axis)).sum * 1000 ≤
      ProgramResourceBounds.work timing env factories axis ops := by
  induction ops with
  | nil => simp [ProgramResourceBounds.work]
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at accepted
    simpa [ProgramResourceBounds.work, Nat.add_mul] using Nat.add_le_add
      (transfer_work_covered timing env axis op (VerifiedResources.factoryDemand factories)
        accepted.1) (ih accepted.2)

/-- Every admitted completion horizon bounds total volume on each bandwidth axis. -/
theorem transfer_volume_bound {timing : SysParams} {env : String → Nat}
    {supply : Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg}
    (certificate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (axis : Axis) (finish : Nat)
    (ends : ∀ window ∈ traceWindows timing env certificate.ops, window.2.1 ≤ finish) :
    (certificate.ops.map (transferUnits env axis)).sum * 1000 ≤ capacity supply axis * finish := by
  have timedTrace : certificate.ops.all (timed timing env) = true := by
    have accepted := certificate.capacity
    simp only [check, Bool.and_eq_true] at accepted
    exact accepted.1.1
  exact (transfer_trace_work_covered timing env factories axis certificate.ops timedTrace).trans
    (ProgramResourceBounds.work_le_capacity_time certificate axis finish ends)

/-- Retiming and reordering cannot change the transferred payload volume. -/
theorem transfer_volume_invariant (env : String → Nat) (axis : Axis)
    {original candidate : List SysOp}
    (same : ProgramResourceBounds.SameInstructions original candidate) :
    (candidate.map (transferUnits env axis)).sum =
      (original.map (transferUnits env axis)).sum := by
  have equal := (same.map (transferUnits env axis)).sum_eq
  simpa [List.map_map, ProgramResourceBounds.withoutStart, transferUnits,
    preparedQubits] using equal

/-- The original instruction volume constrains every independently admitted retiming.
The candidate's completion horizon is quantified; the printed schedule is not a premise. -/
theorem every_schedule_transfer_floor {timing : SysParams} {env : String → Nat}
    {supply : Supply} {factories : List VerifiedResources.FactoryFootprint}
    {dataWidth : Nat} {program : SysProg} (original : List SysOp)
    (candidate : VerifiedResources.Certificate timing env supply factories dataWidth program)
    (same : ProgramResourceBounds.SameInstructions original candidate.ops)
    (axis : Axis) (finish : Nat)
    (ends : ∀ window ∈ traceWindows timing env candidate.ops, window.2.1 ≤ finish) :
    (original.map (transferUnits env axis)).sum * 1000 ≤ capacity supply axis * finish := by
  rw [← transfer_volume_invariant env axis same]
  exact transfer_volume_bound candidate axis finish ends

#verify_clean transfer_rate_le_weight
#verify_clean zero_duration_transfer
#verify_clean transfer_work_covered
#verify_clean transfer_trace_work_covered
#verify_clean transfer_volume_bound
#verify_clean transfer_volume_invariant
#verify_clean every_schedule_transfer_floor
end FormalRV.QParamSpecSys.MachineContract
