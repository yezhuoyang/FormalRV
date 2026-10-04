import FormalRV.QParamSpecSys.Guarded.GuardedCallContracts
import FormalRV.QParamSpecSys.CallMemory.CallMemoryClosedFamily

/-! Assemble immediate opaque calls from their proved local implementations. Branches may vary
on each occurrence, as may borrowed subsets and private blocks. One exact source reification
ties the exported groups to their implementations; the original memory and service checkers
admit the boundaries. Physical protocol composition and whole-trace SSA remain separate. -/
namespace FormalRV.QParamSpecSys.GuardedClosedCallAssembly
open FormalRV.System.SysProg SystemInstrumentPaths SystemInstrumentTrace
open GuardedCallInterface GuardedStateAssembly
set_option autoImplicit false

def summaries (interfaces : Nat → Interface) (i : Nat) : CallMemory.Summary :=
  (interfaces i).summary []

def actions (interfaces : Nat → Interface) (count : Nat) : List CallMemory.Action :=
  CallMemoryIterations.actions (CallMemoryClosedFamily.body (summaries interfaces)) count

/-- Per-callee contracts construct an exact path-indexed opaque plan without interpreting
the caller loop. All private outputs must have been released; all borrowed caller inputs remain.
The same service profile is reserved for every whole window, including skipped-body slack. -/
theorem assemble {timing : SysParams} {env : String → Nat}
    {extra : MachineContract.Axis → SysOp → Nat}
    (interfaces : Nat → Interface) (protocols : Nat → Protocol.State)
    (languages : Nat → Language) (boundary : Nat → Nat)
    (strict : StrictMono boundary) (profile : GadgetServices.Profile)
    (windows : ∀ i, (interfaces i).reservation =
      (⟨boundary i, boundary (i + 1), profile⟩ : GadgetServices.Reservation))
    (inputs : List Lifetimes.Key) (bound count : Nat)
    (unique : Lifetimes.unique inputs = true) (initialRoom : inputs.length ≤ bound)
    (scopes : ∀ i, CallMemoryClosedFamily.Scope inputs (summaries interfaces i))
    (room : ∀ i, inputs.length + (interfaces i).privateSlots ≤ bound)
    (localProof : ∀ i events, languages i events →
      ∃ implementation : Implementation timing env extra (interfaces i) (protocols i) events,
        implementation.summary = summaries interfaces i)
    (events : List Event) (permitted : trips languages (List.range count) events) :
    ∃ groups : List (GadgetServices.CertifiedGroup timing env extra),
      List.Forall₂ (GuardedCallContracts.CallEvidence timing env extra interfaces protocols
        languages (summaries interfaces)) (List.range count) groups ∧
      Reifies events (groups.flatMap GadgetServices.CertifiedGroup.ops) ∧
      ReservationAdmission.parentFits groups ⟨boundary 0, boundary count, profile⟩ = true ∧
      ∃ memory : CallMemory.Certificate timing env (actions interfaces count) inputs,
        memory.final.peak ≤ bound ∧ memory.final.outside.live.map Lifetimes.Lease.key = inputs := by
  obtain ⟨groups, evidence, reified⟩ := GuardedCallContracts.collect_trips
    interfaces protocols languages (summaries interfaces) localProof
    (List.range count) events permitted
  have reservations := GuardedCallContracts.evidence_reservations evidence
  have admitted := GuardedCallContracts.consecutive_reservations boundary strict.monotone
    profile count groups (by simpa only [windows] using reservations)
  have positive (i : Nat) : (summaries interfaces i).start < (summaries interfaces i).finish := by
    simpa only [summaries, Interface.summary, windows] using strict (Nat.lt_succ_self i)
  have separated (i j : Nat) (less : i < j) :
      (summaries interfaces i).finish ≤ (summaries interfaces j).start := by
    simpa only [summaries, Interface.summary, windows] using
      strict.monotone (show i + 1 ≤ j by omega)
  let memory := CallMemoryClosedFamily.certificate timing env inputs (summaries interfaces)
    bound count unique initialRoom scopes positive separated room
  exact ⟨groups, evidence, reified, admitted, memory,
    CallMemoryClosedFamily.peak_bound timing env inputs (summaries interfaces)
      bound count unique initialRoom scopes positive separated room,
    CallMemoryClosedFamily.returned_keys timing env inputs (summaries interfaces)
      bound count unique initialRoom scopes positive separated room⟩

#verify_clean assemble
end FormalRV.QParamSpecSys.GuardedClosedCallAssembly
