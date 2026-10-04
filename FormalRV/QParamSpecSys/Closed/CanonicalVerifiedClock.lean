import FormalRV.QParamSpecSys.Closed.CanonicalClock
import FormalRV.QParamSpecSys.Services.ClockServices
import FormalRV.QParamSpecSys.Composition.ClockCompletion

/-! Reuse a strict physical resource certificate at every later epoch. The machine,
operation payloads, factory contracts and canonical initial state remain fixed. The proof
transports saved execution and all service maxima without reevaluating the operation list.
-/
namespace FormalRV.QParamSpecSys.CanonicalVerifiedClock

open FormalRV.System.SysProg Materialize
set_option autoImplicit false

variable {timing : SysParams} {env : String → Nat} {supply : MachineContract.Supply}
  {factories : List VerifiedResources.FactoryFootprint} {width : Nat} {body : SysProg}

theorem machine_check (ops : List SysOp) (peak delta : Nat) :
    MachineContract.check timing env supply peak (ops.map (ClockTranslation.operation env delta))
      (VerifiedResources.factoryDemand factories) =
    MachineContract.check timing env supply peak ops
      (VerifiedResources.factoryDemand factories) := by
  simp only [MachineContract.check, ClockTranslation.peak_shift, List.all_map, Function.comp_def]
  rfl

theorem saved_complete
    (saved : VerifiedResources.Certificate timing env supply factories width body) :
    Protocol.complete (ClockTranslation.ofVerified saved).protocolAfter = true := by
  simpa [Protocol.check, saved.exactTrace, (ClockTranslation.ofVerified saved).protocol]
    using saved.protocol

noncomputable def certificate
    (saved : VerifiedResources.Certificate timing env supply factories width body) (delta : Nat) :
    VerifiedResources.Certificate timing env supply factories width
      (asProgram (saved.ops.map (ClockTranslation.operation env delta))) := by
  apply ExecutionComposition.verified (CanonicalClock.execution (ClockTranslation.ofVerified saved)
    delta)
  · simpa only [List.all_map, Function.comp_def] using saved.supportedTrace
  · simpa only [List.all_map, Function.comp_def] using saved.factoryContracts
  · exact (CanonicalClock.closed (ClockTranslation.ofVerified saved) delta).trans saved.returned
  · exact (CanonicalClock.complete (ClockTranslation.ofVerified saved) delta).trans
      (saved_complete saved)
  · rw [machine_check]
    exact saved.capacity

theorem exact_operations
    (saved : VerifiedResources.Certificate timing env supply factories width body) (delta : Nat) :
    (certificate saved delta).ops = saved.ops.map (ClockTranslation.operation env delta) := rfl

theorem exact_peak
    (saved : VerifiedResources.Certificate timing env supply factories width body) (delta : Nat) :
    (certificate saved delta).ledger.peak = saved.ledger.peak :=
  CanonicalClock.peak (ClockTranslation.ofVerified saved) delta

theorem completion
    (saved : VerifiedResources.Certificate timing env supply factories width body)
    (delta : Nat) (nonempty : saved.ops ≠ []) :
    TextResourceAudit.completionNs timing env (certificate saved delta).ops =
      TextResourceAudit.completionNs timing env saved.ops + delta :=
  ClockTranslation.completion timing env delta saved.ops nonempty

theorem budget
    (saved : VerifiedResources.Certificate timing env supply factories width body)
    {bound finish : Nat} (within : AuthoredResourceSpec.Budget.check ⟨bound, finish⟩ saved = true)
    (delta : Nat) : AuthoredResourceSpec.Budget.check ⟨bound, finish + delta⟩
      (certificate saved delta) = true := by
  simp only [AuthoredResourceSpec.Budget.check, Bool.and_eq_true] at within ⊢
  refine ⟨?_, ?_⟩
  · rw [exact_peak]
    exact within.1
  · have shifted (start hold : Nat) : start + delta + hold = start + hold + delta := by omega
    simpa only [exact_operations, MachineContract.traceWindows, List.all_map,
      Function.comp_def, ClockTranslation.start, shifted, Nat.add_le_add_iff_right] using within.2

#verify_clean machine_check
#verify_clean saved_complete
#verify_clean certificate
#verify_clean exact_operations
#verify_clean exact_peak
#verify_clean completion
#verify_clean budget

end FormalRV.QParamSpecSys.CanonicalVerifiedClock
