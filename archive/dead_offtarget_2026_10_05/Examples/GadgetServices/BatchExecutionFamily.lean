import FormalRV.Examples.GadgetServices.BatchMemoryFamily
import FormalRV.QParamSpecSys.Services.IterationResources

/-! Physical/protocol and six-axis admission for the mixed batch, uniformly in its length.
The opaque-memory theorem is in BatchMemoryFamily; neither theorem evaluates the full loop.
-/
namespace FormalRV.Examples.GadgetServices.BatchExecutionFamily
open FormalRV.System.SysProg FormalRV.QEC.Parametric FormalRV.QParamSpecSys
open BatchMemoryFamily
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

@[simp] theorem gate_time : QuantifiedNested.timing.gate1qNs = 100 := by decide +kernel

def body (abase epoch i : Nat) : List SysOp :=
  [operation (.requestAncilla (.lit 1)) abase i (epoch + i * 1000),
   SingleGateCall.operation 0 (epoch + i * 1000),
   operation (.releaseAncilla (.lit 1)) abase i (epoch + (i + 1) * 1000)]

def memory (epoch : Nat) : Nat → Lifetimes.Ledger
  | 0 => Lifetimes.initial [(.data, 0)]
  | i + 1 => ⟨[⟨(.data, 0), epoch + i * 1000 + 100⟩], 2, epoch + (i + 1) * 1000⟩

def protocol (epoch : Nat) : Nat → Protocol.State
  | 0 => Protocol.initial []
  | i + 1 => ⟨[], [], epoch + (i + 1) * 1000⟩

theorem local_memory (env : String → Nat) (abase epoch i : Nat) :
    Lifetimes.run QuantifiedNested.timing env (body abase epoch i) (memory epoch i) =
      some (memory epoch (i + 1)) := by
  cases i <;>
    simp (disch := omega) [Lifetimes.run, Lifetimes.step, Lifetimes.validStep, Lifetimes.shapeOK,
      Lifetimes.validSites, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
      Lifetimes.unique, Lifetimes.allocationKeys, Lifetimes.workspaceKeys, Lifetimes.usedKeys,
      Lifetimes.releasedKeys, Lifetimes.available, Lifetimes.advance, Lifetimes.initial,
      body, operation, SingleGateCall.operation, memory, Time.toNs, IdxExpr.eval,
      opHoldNsAt, opHoldNs, Nat.add_mul, Nat.add_assoc, List.filter]

theorem local_protocol (env : String → Nat) (abase epoch i : Nat) :
    Protocol.run QuantifiedNested.timing env (body abase epoch i) (protocol epoch i) =
      some (protocol epoch (i + 1)) := by
  cases i <;>
    simp [Protocol.run, Protocol.step, Protocol.validStep, Protocol.routeOK,
      Protocol.recordsOK, Protocol.bandsValid, Protocol.recordKeys, Protocol.advance,
      Protocol.initial, body, operation, SingleGateCall.operation, protocol,
      Time.toNs, nexpr_eval, Nat.add_mul]

def reservation (epoch i : Nat) : GadgetServices.Reservation :=
  ⟨epoch + i * 1000, epoch + (i + 1) * 1000, ⟨1, 0, 0, 0, 0, 1⟩⟩

theorem local_services (env : String → Nat) (abase epoch i : Nat) :
    GadgetServices.check QuantifiedNested.timing env (VerifiedResources.factoryDemand [])
      (reservation epoch i) (body abase epoch i) = true := by
  simp (disch := omega) [GadgetServices.check, reservation, body, operation,
    SingleGateCall.operation,
    MachineContract.traceWindows, Laws.peakSpec, Laws.loadAt, Laws.covers,
    MachineContract.Axis.all, MachineContract.weight, MachineContract.ratePerUs,
    MachineContract.preparedQubits, VerifiedResources.factoryDemand,
    GadgetServices.Profile.capacity, wGate, wMagicAt, wMagic, wDecodeAt, bandBits,
    opHoldNsAt, opHoldNs, Time.toNs, IdxExpr.eval, Nat.add_mul, Nat.add_assoc, List.filter]

def group (env : String → Nat) (abase epoch i : Nat) :
    GadgetServices.CertifiedGroup QuantifiedNested.timing env
      (VerifiedResources.factoryDemand []) :=
  ⟨reservation epoch i, body abase epoch i, local_services env abase epoch i⟩

def callee (env : String → Nat) (abase epoch i : Nat) :
    ExecutionComposition.Certificate QuantifiedNested.timing env (body abase epoch i)
      (memory epoch i) (protocol epoch i) 2 :=
  ⟨memory epoch (i + 1), protocol epoch (i + 1), local_memory env abase epoch i,
    local_protocol env abase epoch i, Nat.le_refl _⟩

def trace (abase epoch n : Nat) : List SysOp := (List.range n).flatMap (body abase epoch)

theorem static_checks (env : String → Nat) (abase epoch i : Nat) :
    (body abase epoch i).all (VerifiedResources.supported env) = true ∧
    (body abase epoch i).all (VerifiedResources.factoryFits QuantifiedNested.timing env []) =
      true ∧
    (body abase epoch i).all (MachineContract.timed QuantifiedNested.timing env) = true := by
  simp [body, operation, SingleGateCall.operation, VerifiedResources.supported,
    VerifiedResources.factoryFits, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt,
    MachineContract.timed, opHoldNsAt, opHoldNs, nexpr_eval]

theorem resources (env : String → Nat) (abase epoch n : Nat) :
    ∃ result : VerifiedResources.Certificate QuantifiedNested.timing env QuantifiedNested.supply
      [] 1 (Materialize.asProgram (trace abase epoch n)),
      result.ledger = memory epoch n ∧ result.ledger.peak ≤ 2 := by
  apply IterationResources.verified (group env abase epoch) (memory epoch) (protocol epoch)
    n rfl rfl (by change 1 ≤ 2; decide +kernel) (fun i _ ↦ callee env abase epoch i)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · intro i j hij _
    change epoch + (i + 1) * 1000 ≤ epoch + j * 1000
    omega
  · intro i _ axis
    change (⟨1, 0, 0, 0, 0, 1⟩ : GadgetServices.Profile).capacity axis ≤
      MachineContract.capacity QuantifiedNested.supply axis
    cases axis <;> decide +kernel
  · decide +kernel
  · exact fun i _ ↦ (static_checks env abase epoch i).1
  · exact fun i _ ↦ (static_checks env abase epoch i).2.1
  · exact fun i _ ↦ (static_checks env abase epoch i).2.2
  · cases n <;> rfl
  · cases n <;> rfl

theorem upper_time (env : String → Nat) (abase epoch n : Nat) :
    TextResourceAudit.completionNs QuantifiedNested.timing env (trace abase epoch n) ≤
      epoch + n * 1000 := by
  apply IterationResources.completion (group env abase epoch) n (epoch + n * 1000)
  intro i hi
  change epoch + (i + 1) * 1000 ≤ epoch + n * 1000
  omega

theorem work_per_trip (env : String → Nat) (abase epoch i : Nat) :
    ProgramResourceBounds.work QuantifiedNested.timing env [] .ancilla (body abase epoch i) =
      1000 := by
  simp [ProgramResourceBounds.work, body, operation, SingleGateCall.operation,
    MachineContract.weight, MachineContract.preparedQubits, MachineContract.ratePerUs,
    VerifiedResources.factoryDemand, opHoldNsAt, opHoldNs, nexpr_eval]

theorem work (env : String → Nat) (abase epoch n : Nat) :
    ProgramResourceBounds.work QuantifiedNested.timing env [] .ancilla (trace abase epoch n) =
      n * 1000 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have last := work_per_trip env abase epoch n
      simpa [trace, List.range_succ, ProgramResourceBounds.work, List.sum_append, Nat.add_mul]
        using congrArg₂ (· + ·) ih last

theorem lower_time (env : String → Nat) (abase epoch n : Nat) {p : SysProg}
    (candidate : VerifiedResources.Certificate QuantifiedNested.timing env QuantifiedNested.supply
      [] 1 p) (same : ProgramResourceBounds.SameInstructions (trace abase epoch n) candidate.ops) :
    n * 1000 ≤ TextResourceAudit.completionNs QuantifiedNested.timing env candidate.ops := by
  have bound := ProgramResourceBounds.every_schedule_work_floor (trace abase epoch n) candidate
    same .ancilla _ ((TextResourceAudit.completion_le_iff _ _ _ _).mp (Nat.le_refl _))
  rw [work] at bound
  change n * 1000 ≤ 1 * TextResourceAudit.completionNs _ _ _ at bound
  simpa using bound

theorem allocation_keys (env : String → Nat) (abase epoch n : Nat) :
    (trace abase epoch n).flatMap (Lifetimes.allocationKeys env) =
      (List.range n).map (fun i ↦ (Reg.anc, abase + i)) := by
  simp [trace, List.flatMap_assoc, body, operation, SingleGateCall.operation,
    Lifetimes.allocationKeys, Lifetimes.keysOf, Lifetimes.siteKeys, siteKeysAt, nexpr_eval,
    ← List.map_eq_flatMap]

theorem ancilla_ssa (env : String → Nat) (abase epoch n : Nat) :
    ((trace abase epoch n).flatMap (Lifetimes.allocationKeys env)).Nodup := by
  rw [allocation_keys]
  apply List.Nodup.map _ List.nodup_range
  intro i j same
  have equal := congrArg Prod.snd same
  exact Nat.add_left_cancel equal

theorem lower_qubits (env : String → Nat) (abase epoch n : Nat) (positive : 0 < n)
    {p : SysProg}
    (candidate : VerifiedResources.Certificate QuantifiedNested.timing env QuantifiedNested.supply
      [] 1 p) (same : ProgramResourceBounds.SameInstructions (trace abase epoch n) candidate.ops) :
    2 ≤ candidate.ledger.peak := by
  have permanent : ∀ op ∈ trace abase epoch n, ∀ key ∈ [(Reg.data, 0)],
      key ∉ Lifetimes.releasedKeys env op := by
    intro op member key held
    simp only [List.mem_singleton] at held
    subst key
    obtain ⟨i, _, member⟩ := List.mem_flatMap.mp member
    simp only [body, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      simp [operation, SingleGateCall.operation, Lifetimes.releasedKeys, Lifetimes.keysOf,
        Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
  have member : operation (.requestAncilla (.lit 1)) abase 0 epoch ∈ trace abase epoch n := by
    apply List.mem_flatMap.mpr
    exact ⟨0, List.mem_range.mpr positive, by simp [body]⟩
  have distinct : ([(Reg.data, 0)] ++ CausalLowerBounds.occupied env
      (operation (.requestAncilla (.lit 1)) abase 0 epoch)).Nodup := by
    simp [CausalLowerBounds.occupied, operation, Lifetimes.allocationKeys,
      Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.keysOf,
      Lifetimes.siteKeys, siteKeysAt, nexpr_eval]
  have bound := PersistentFootprint.every_schedule_floor [(Reg.data, 0)] candidate same
    (List.Subset.refl _) permanent _ member distinct
  simpa [CausalLowerBounds.occupied, operation, Lifetimes.allocationKeys,
    Lifetimes.workspaceKeys, Lifetimes.usedKeys, Lifetimes.keysOf,
    Lifetimes.siteKeys, siteKeysAt, nexpr_eval] using bound

/-- An admitted witness attains both independent floors; the lower bounds are non-vacuous. -/
theorem optimal_zero_epoch (env : String → Nat) (abase n : Nat) (positive : 0 < n) :
    ∃ result : VerifiedResources.Certificate QuantifiedNested.timing env QuantifiedNested.supply
      [] 1 (Materialize.asProgram (trace abase 0 n)),
      result.ops = trace abase 0 n ∧
      TextResourceAudit.completionNs QuantifiedNested.timing env result.ops = n * 1000 ∧
      result.ledger.peak = 2 := by
  obtain ⟨result, _, peak⟩ := resources env abase 0 n
  have exactOps : result.ops = trace abase 0 n := by
    have exactTrace := result.exactTrace
    rw [Materialize.flatten_asProgram] at exactTrace
    exact (Option.some.inj exactTrace).symm
  have same : ProgramResourceBounds.SameInstructions (trace abase 0 n) result.ops := by
    rw [exactOps]
    exact List.Perm.refl _
  refine ⟨result, exactOps, Nat.le_antisymm ?_ (lower_time env abase 0 n result same),
    Nat.le_antisymm peak (lower_qubits env abase 0 n positive result same)⟩
  rw [exactOps]
  simpa using upper_time env abase 0 n

#verify_clean resources
#verify_clean upper_time
#verify_clean lower_time
#verify_clean ancilla_ssa
#verify_clean lower_qubits
#verify_clean optimal_zero_epoch
end FormalRV.Examples.GadgetServices.BatchExecutionFamily
