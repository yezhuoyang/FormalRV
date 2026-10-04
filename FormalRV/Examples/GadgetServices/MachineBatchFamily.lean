import FormalRV.Examples.GadgetServices.BatchMemoryFamily
import FormalRV.QParamSpecSys.Services.IterationResources
import FormalRV.QParamSpecSys.Machine.MachineRates

/-! A batch proof quantified over machine timing and capacity, not a fixed nanosecond period.
Preparation and the data gate run concurrently. The chosen period is their maximum latency;
the rounded preparation rate must fit the machine's ancilla bandwidth.
-/
namespace FormalRV.Examples.GadgetServices.MachineBatchFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open BatchMemoryFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def profile (timing : SysParams) : GadgetServices.Profile :=
  ⟨1, 0, 0, 0, 0, MachineContract.ratePerUs 1 timing.resetNs⟩

structure Context where
  timing : SysParams
  supply : MachineContract.Supply
  resetPositive : 0 < timing.resetNs
  gatePositive : 0 < timing.gate1qNs
  qubits : 2 ≤ supply.qubits
  admitted : ∀ axis, (profile timing).capacity axis ≤ MachineContract.capacity supply axis

def period (c : Context) : Nat := max c.timing.resetNs c.timing.gate1qNs

theorem reset_le (c : Context) : c.timing.resetNs ≤ period c := Nat.le_max_left _ _
theorem gate_le (c : Context) : c.timing.gate1qNs ≤ period c := Nat.le_max_right _ _

/-- Preparation latency and bandwidth jointly admit this batch's one-qubit request. -/
theorem preparation_capacity (c : Context) :
    1000 ≤ c.supply.ancillaQubitsPerUs * c.timing.resetNs := by
  have bound := c.admitted .ancilla
  change MachineContract.ratePerUs 1 c.timing.resetNs ≤ c.supply.ancillaQubitsPerUs at bound
  simpa using (MachineContract.ratePerUs_le_iff 1 c.timing.resetNs
    c.supply.ancillaQubitsPerUs c.resetPositive).mp bound

def body (c : Context) (abase epoch i : Nat) : List SysOp :=
  [operation (.requestAncilla (.lit 1)) abase i (epoch + i * period c),
   SingleGateCall.operation 0 (epoch + i * period c),
   operation (.releaseAncilla (.lit 1)) abase i (epoch + (i + 1) * period c)]

def memory (c : Context) (epoch : Nat) : Nat → Lifetimes.Ledger
  | 0 => Lifetimes.initial [(.data, 0)]
  | i + 1 => ⟨[⟨(.data, 0), epoch + i * period c + c.timing.gate1qNs⟩], 2,
      epoch + (i + 1) * period c⟩

def protocol (c : Context) (epoch : Nat) : Nat → Protocol.State
  | 0 => Protocol.initial []
  | i + 1 => ⟨[], [], epoch + (i + 1) * period c⟩

theorem local_memory (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    Lifetimes.run c.timing env (body c abase epoch i) (memory c epoch i) =
      some (memory c epoch (i + 1)) := by
  have hr := c.resetPositive
  have hg := c.gatePositive
  have hrd := reset_le c
  have hgd := gate_le c
  cases i <;>
    simp (disch := omega) [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
      Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
      body, operation, SingleGateCall.operation, memory, Time.toNs, IdxExpr.eval,
      opHoldNsAt, opHoldNs, Nat.add_mul, Nat.add_assoc, List.filter, hr, hg, hrd, hgd] <;> omega

theorem local_protocol (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    Protocol.run c.timing env (body c abase epoch i) (protocol c epoch i) =
      some (protocol c epoch (i + 1)) := by
  cases i <;>
    simp [Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK,
      Protocol.recordsOK, Protocol.bandsValid, Protocol.recordKeys, Protocol.advance,
      Protocol.initial, body, operation, SingleGateCall.operation, protocol,
      Time.toNs, nexpr_eval, Nat.add_mul]

def reservation (c : Context) (epoch i : Nat) : GadgetServices.Reservation :=
  ⟨epoch + i * period c, epoch + (i + 1) * period c, profile c.timing⟩

theorem local_services (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    GadgetServices.check c.timing env (VerifiedResources.factoryDemand [])
      (reservation c epoch i) (body c abase epoch i) = true := by
  have hr := c.resetPositive
  have hg := c.gatePositive
  have hrd := reset_le c
  have hgd := gate_le c
  simp (disch := omega) [GadgetServices.check, reservation, profile, body, operation,
    SingleGateCall.operation, MachineContract.traceWindows, Laws.peakSpec, Laws.loadAt,
    Laws.covers, MachineContract.Axis.all, MachineContract.weight, MachineContract.preparedQubits,
    VerifiedResources.factoryDemand, GadgetServices.Profile.capacity, wGate, wMagicAt,
    wMagic, wDecodeAt, bandBits, opHoldNsAt, opHoldNs, Time.toNs, IdxExpr.eval,
    Nat.add_mul, Nat.add_assoc, List.filter, hr, hg, hrd, hgd,
    MachineContract.ratePerUs_zero _ hr, MachineContract.ratePerUs_zero _ hg,
    Nat.not_lt.mpr hrd, Nat.not_lt.mpr hgd, Nat.ne_of_gt (hr.trans_le hrd)]

def group (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    GadgetServices.CertifiedGroup c.timing env (VerifiedResources.factoryDemand []) :=
  ⟨reservation c epoch i, body c abase epoch i, local_services c env abase epoch i⟩

def callee (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    ExecutionComposition.Certificate c.timing env (body c abase epoch i)
      (memory c epoch i) (protocol c epoch i) 2 :=
  ⟨memory c epoch (i + 1), protocol c epoch (i + 1), local_memory c env abase epoch i,
    local_protocol c env abase epoch i, Nat.le_refl _⟩

def trace (c : Context) (abase epoch n : Nat) : List SysOp :=
  (List.range n).flatMap (body c abase epoch)

theorem static_checks (c : Context) (env : String → Nat) (abase epoch i : Nat) :
    (body c abase epoch i).all (VerifiedResources.supported env) = true ∧
    (body c abase epoch i).all (VerifiedResources.factoryFits c.timing env []) = true ∧
    (body c abase epoch i).all (MachineContract.timed c.timing env) = true := by
  have hr := c.resetPositive
  have hg := c.gatePositive
  simp [body, operation, SingleGateCall.operation, VerifiedResources.supported,
    VerifiedResources.factoryFits, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    MachineContract.timed, opHoldNsAt, opHoldNs, nexpr_eval, hr, hg]

theorem resources (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    ∃ result : VerifiedResources.Certificate c.timing env c.supply [] 1
      (Materialize.asProgram (trace c abase epoch n)),
      result.ledger = memory c epoch n ∧ result.ledger.peak ≤ 2 := by
  apply IterationResources.verified (group c env abase epoch) (memory c epoch) (protocol c epoch)
    n rfl rfl (by change 1 ≤ 2; decide +kernel) (fun i _ ↦ callee c env abase epoch i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro i j hij _
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (period c) (Nat.succ_le_of_lt hij)) epoch
  · intro i _ axis
    exact c.admitted axis
  · exact c.qubits
  · exact fun i _ ↦ (static_checks c env abase epoch i).1
  · exact fun i _ ↦ (static_checks c env abase epoch i).2.1
  · exact fun i _ ↦ (static_checks c env abase epoch i).2.2
  · cases n <;> rfl
  · cases n <;> rfl

theorem upper_time (c : Context) (env : String → Nat) (abase epoch n : Nat) :
    TextResourceAudit.completionNs c.timing env (trace c abase epoch n) ≤
      epoch + n * max c.timing.resetNs c.timing.gate1qNs := by
  apply IterationResources.completion (group c env abase epoch) n (epoch + n * period c)
  intro i hi
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (period c) (Nat.succ_le_of_lt hi)) epoch

theorem work (c : Context) (env : String → Nat) (abase epoch n : Nat)
    (axis : MachineContract.Axis) :
    ProgramResourceBounds.work c.timing env [] axis (trace c abase epoch n) =
      n * ProgramResourceBounds.work c.timing env [] axis (body c abase epoch 0) := by
  have localWork (i : Nat) : ProgramResourceBounds.work c.timing env [] axis
      (body c abase epoch i) =
      ProgramResourceBounds.work c.timing env [] axis (body c abase epoch 0) := by
    cases axis <;> rfl
  induction n with
  | zero => simp [trace, ProgramResourceBounds.work]
  | succ n ih =>
      simpa [trace, List.range_succ, ProgramResourceBounds.work, List.sum_append, Nat.add_mul]
        using congrArg₂ (· + ·) ih (localWork n)

theorem every_schedule_floor (c : Context) (env : String → Nat) (abase epoch n : Nat)
    {p : SysProg} (candidate : VerifiedResources.Certificate c.timing env c.supply [] 1 p)
    (same : ProgramResourceBounds.SameInstructions (trace c abase epoch n) candidate.ops)
    (axis : MachineContract.Axis) :
    n * ProgramResourceBounds.work c.timing env [] axis (body c abase epoch 0) ≤
      MachineContract.capacity c.supply axis *
        TextResourceAudit.completionNs c.timing env candidate.ops := by
  have bound := ProgramResourceBounds.every_schedule_work_floor (trace c abase epoch n) candidate
    same axis _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at bound
  exact bound

#verify_clean preparation_capacity
#verify_clean resources
#verify_clean upper_time
#verify_clean every_schedule_floor
end FormalRV.Examples.GadgetServices.MachineBatchFamily
